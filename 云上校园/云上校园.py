#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
云上校园 CLI — 单文件完整版（无需项目其他文件）
================================================
auth: xiaohai
data: 2026-09-02
功能链路：
  学校模糊搜索 → 登录（密码/短信·自动滑块）→ 个人信息 → 校园应用(H5凭证链接)
  → 消息 → 考勤状态/打卡记录 → 查寝签到（地址自动识别经纬度 → 服务端判定提交）

依赖: pip install requests pycryptodome pillow numpy
用法: python 云上校园.py
声明: 仅用于学习研究与自有账号的授权测试。
"""
import base64
import datetime
import getpass
import io
import json
import re
import time
import uuid

import requests
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad

# ================= 静态配置 =================
BASE_URL = "https://yunshangxiaoyuan.edu-hn.com"
CLIENT_ID = "672c0df82e1e4f53b07937db723dd9f3"
CLIENT_SECRET = "ADFD587F5E2AA485983889455D318325"
REDIRECT_URI = BASE_URL
APP_CODE = "11"
ATTEND_CLIENT_ID = "86ed347c1c1c4d95b7b4f3a26e0e13f0"
ATTEND_REDIRECT = BASE_URL + "/api/attendance/app-api/attendanceEntry"
UA = ("Mozilla/5.0 (Linux; Android 16; V2309A Build/TKQ1.221114.001; wv) "
      "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/108.0.0.0 "
      "Mobile Safari/537.36 x5/0.0.0 uni-app")
AMAP_KEY = ""   # 可选：填入高德 Web 服务 Key 提升"地址→坐标"精度（留空走 OSM 兜底）


# ================= 工具 =================
def info(msg):
    print(f"  {msg}")


def warn(msg):
    print(f"  [!] {msg}")


def ask(prompt, password=False):
    try:
        if password:
            import sys
            if sys.stdin.isatty():
                return getpass.getpass(prompt)
            return input(prompt).strip()
        return input(prompt).strip()
    except (EOFError, KeyboardInterrupt):
        raise SystemExit("\n再见")


def http_retry(fn, tries=3, base_wait=2):
    """网络退避重试（服务端偶发断连限流）"""
    last = None
    for i in range(tries):
        try:
            return fn()
        except requests.exceptions.SSLError as e:
            raise RuntimeError("HTTPS 证书校验或 TLS 握手失败，请检查系统时间和受信任的 CA 证书。") from e
        except requests.RequestException as e:
            last = e
            time.sleep(base_wait + i * 2)
    raise RuntimeError(f"网络多次失败: {last}")


# ================= 滑块算法 =================
def aes_ecb_encrypt(plain: str, key_str: str) -> str:
    """AES-128-ECB + PKCS7 + Base64"""
    ct = AES.new(key_str.encode("utf-8"), AES.MODE_ECB).encrypt(pad(plain.encode(), 16))
    return base64.b64encode(ct).decode()


def detect_gap_x(orig_b64: str, jig_b64: str):
    import numpy as np
    from PIL import Image

    src = np.array(Image.open(io.BytesIO(base64.b64decode(orig_b64))).convert("RGB"), dtype=float)
    jig = np.array(Image.open(io.BytesIO(base64.b64decode(jig_b64))))
    if jig.ndim != 3 or jig.shape[2] != 4:
        return 100, 0.0
    cut = jig[:, :, :3].astype(float)
    alpha = jig[:, :, 3] > 128
    if alpha.sum() < 100:
        return 100, 0.0
    ys, xs = np.where(alpha)
    y0, y1, x0 = int(ys.min()), int(ys.max()) + 1, int(xs.min())
    cut, alpha = cut[y0:y1], alpha[y0:y1]
    amask = np.repeat(alpha[:, :, None], 3, axis=2)

    def edges(img):
        e = np.zeros_like(img)
        e[:, :-1] = np.abs(np.diff(img, axis=1))   # 左对齐差分
        return e

    e_cut = edges(cut) * amask
    n = float(alpha.sum() * 3)
    t_norm = (e_cut - e_cut.sum() / n) * amask
    t_sq = (t_norm ** 2).sum()
    e_src = edges(src)
    bw = cut.shape[1]

    best, bx = -2.0, 60
    for x in range(max(2, x0), src.shape[1] - bw - 2):
        band = e_src[y0:y1, x:x + bw]
        if band.shape[0] != cut.shape[0]:
            continue
        win = band * amask
        wn = win - win.sum() / n
        denom = (t_sq * (wn ** 2).sum()) ** 0.5 + 1e-9
        ncc = float((t_norm * wn).sum() / denom)
        if ncc > best:
            best, bx = ncc, x
    return max(1, bx - x0), best


# ================= 门户客户端 =================
class PortalClient:
    def __init__(self, customer_code="9130217"):
        self.customer_code = customer_code
        self.device_id = "cli-" + uuid.uuid4().hex[:16]
        self.cid = "cid-" + uuid.uuid4().hex[:12]
        self.s = requests.Session()
        self.s.headers.update({"User-Agent": UA})
        self.access_token = ""
        self.refresh_token = ""
        self.guid = ""
        self.username = ""

    def _req(self, method, path, *, json_body=None, form=None, headers=None, auth=True):
        h = {"Content-Type": "application/json", "x-deepcloud-from": "client"}
        if headers:
            h.update(headers)
        if auth and self.access_token:
            h["authorization"] = self.access_token
        if form is not None:
            h["Content-Type"] = "application/x-www-form-urlencoded"
        r = http_retry(lambda: self.s.request(method, BASE_URL + path, json=json_body,
                                              data=form, headers=h, timeout=20))
        try:
            return r.status_code, r.json()
        except ValueError:
            return r.status_code, {"_raw": r.text[:300]}

    # ---- 学校 ----
    @staticmethod
    def search_schools(keyword=""):
        code, resp = PortalClient()._req("POST", "/api/mhpt/api/customer/unLoginCustomerList",
                                          json_body={"appCode": APP_CODE}, auth=False)
        items = (resp.get("data") or []) if resp.get("result") else []
        if not keyword:
            return items
        kw = keyword.strip().lower()

        def rank(it):
            name, cid = (it.get("name") or "").lower(), (it.get("customerCode") or "").lower()
            if kw in (name, cid):
                return 0
            if cid.startswith(kw):
                return 1
            if name.startswith(kw):
                return 2
            if kw in name:
                return 3
            return 99
        scored = sorted([(rank(i), i) for i in items if rank(i) < 99], key=lambda x: x[0])
        return [i for _, i in scored]

    # ---- 滑块 ----
    def solve_captcha(self, max_refresh=2):
        for attempt in range(max_refresh + 1):
            _, resp = self._req("POST", "/api/dt-commons/captcha/get",
                                json_body={"captchaType": "blockPuzzle",
                                           "clientUid": "slider-" + uuid.uuid4().hex,
                                           "ts": int(time.time() * 1000)},
                                headers={"x-deepcloud-from": "admin"}, auth=False)
            rep = resp.get("repData") or {}
            if resp.get("repCode") != "0000" or not rep.get("token"):
                raise RuntimeError(f"验证码获取失败: {resp.get('repMsg') or resp}")
            move, ncc = detect_gap_x(rep["originalImageBase64"], rep["jigsawImageBase64"])
            if ncc < 0.30 and attempt < max_refresh:
                continue
            pj = aes_ecb_encrypt(json.dumps({"x": move, "y": 5}, separators=(",", ":")),
                                 rep["secretKey"])
            _, chk = self._req("POST", "/api/dt-commons/captcha/check",
                               json_body={"captchaType": "blockPuzzle",
                                          "pointJson": pj, "token": rep["token"]},
                               headers={"x-deepcloud-from": "admin"}, auth=False)
            return chk.get("repCode") == "0000", rep["token"], pj, chk
        raise RuntimeError("拼图多次低置信，请重试")

    def send_sms(self, mobile):
        ok, token, pj, chk = self.solve_captcha()
        if not ok:
            return False, f"滑块未通过: {chk.get('repMsg')}"
        _, resp = self._req("POST",
                            "/api/ucenter-service-provider/api/sms/code/captcha/send",
                            json_body={"mobile_no": mobile, "key": self.device_id,
                                       "token": token, "pointJson": pj,
                                       "customerCode": self.customer_code}, auth=False)
        if resp.get("code") == 200:
            return True, "验证码已发送"
        return False, resp.get("message") or str(resp)

    # ---- 登录 ----
    def _oauth(self, form):
        _, resp = self._req("POST", "/open/access_token", form=form, auth=False)
        if resp.get("access_token"):
            self.access_token = resp["access_token"]
            self.refresh_token = resp.get("refresh_token", "")
            return True, resp
        return False, resp

    def login_password(self, username, password):
        return self._oauth({
            "client_id": CLIENT_ID, "client_secret": CLIENT_SECRET,
            "redirect_uri": REDIRECT_URI, "grant_type": "password",
            "username": username, "password": password, "loginType": "2",
            "customerCode": self.customer_code, "cid": self.cid})

    def login_sms(self, mobile, code):
        return self._oauth({
            "client_id": CLIENT_ID, "client_secret": CLIENT_SECRET,
            "redirect_uri": REDIRECT_URI, "grant_type": "password",
            "username": mobile, "password": code, "loginType": "1", "cid": self.cid})

    def login_err(self, resp):
        msg = resp.get("error_description") or resp.get("message") or "登录失败"
        if resp.get("code") == 500 or msg == "Internal Server Error":
            return ("登录服务暂时不可用（短时多次失败触发服务端风控："
                    "账号错5次锁30分钟，IP级限制同理），稍后再试")
        if resp.get("error") == "account_locked":
            m = (int(resp.get("lockRemainSeconds") or 1800) + 59) // 60
            return f"账号已锁定，约 {m} 分钟后解锁"
        return msg

    def refresh(self):
        if not self.refresh_token:
            return False, {}
        return self._oauth({
            "client_id": CLIENT_ID, "client_secret": CLIENT_SECRET,
            "redirect_uri": REDIRECT_URI, "grant_type": "refresh_token",
            "refresh_token": self.refresh_token})

    # ---- 登录后 ----
    def _guid(self):
        if not self.guid:
            _, r = self._req("GET", "/api/open-auth/api/open/user/rnuser")
            if r.get("code") == 200:
                self.guid = (r.get("data") or {}).get("guid", "")
            else:
                raise RuntimeError(r.get("message") or "获取 guid 失败")

    def profile(self):
        self._guid()
        _, r = self._req("GET", f"/api/mhpt/api/getUserInfo?guid={self.guid}&appCode={APP_CODE}")
        if r.get("code") == 401:
            ok, resp = self.refresh()
            if not ok:
                raise RuntimeError("登录已过期，请重新登录")
            _, r = self._req("GET", f"/api/mhpt/api/getUserInfo?guid={self.guid}&appCode={APP_CODE}")
        if r.get("code") != 200:
            raise RuntimeError(r.get("message") or "获取用户信息失败")
        d = r.get("data") or {}
        auth = ((d.get("dtUserInfo") or {}).get("userAuthInfo")) or {}
        return {"姓名": d.get("name") or auth.get("name") or "",
                "角色": d.get("role") or "",
                "手机号": auth.get("mobileNo") or "",
                "身份证": ((auth.get("idcardNo") or "")[:4] + "**********") if auth.get("idcardNo") else "",
                "guid": self.guid, "学校": d.get("customerName") or ""}

    def apps(self):
        self._guid()
        _, r = self._req("POST", "/api/mhpt/api/indexAuth",
                         json_body={"appCode": APP_CODE, "guid": self.guid})
        data = r.get("data") or {}
        out = []
        for g in ("coreApps", "subApps", "subClassApps"):
            for a in (data.get(g) or []):
                if isinstance(a, dict) and a.get("path"):
                    out.append((a.get("name", ""), a["path"]))
        return out

    def h5_url(self, path):
        sep = "&" if "?" in path else "?"
        return (f"{path}{sep}token={self.access_token}&customerId={self.customer_code}"
                f"&systemType=android&versioncode=111225101&UAinfo=yunshangxiaoyuan")

    def messages(self):
        _, cnt = self._req("GET", "/api/app-notice/messageNotice/count")
        _, page = self._req("POST", "/api/app-notice/messageNotice/page",
                            json_body={"pageNum": 1, "pageSize": 10})
        recs = ((page.get("data") or {}).get("records")) or []
        return cnt.get("data"), recs


# ================= 考勤（查寝签到）客户端 =================
class AttendanceClient:

    def __init__(self, portal: PortalClient):
        self.p = portal
        self.s = portal.s
        self.token = ""

    def _ensure(self):
        if self.token:
            return
        url = (f"{BASE_URL}/open/oauth2/authorize?client_id={ATTEND_CLIENT_ID}"
               f"&redirect_uri={ATTEND_REDIRECT}&response_type=code"
               f"&token={self.p.access_token}&customerId={self.p.customer_code}"
               f"&systemType=android&versioncode=111225101&UAinfo=yunshangxiaoyan&type=application")
        r1 = http_retry(lambda: self.s.get(url, timeout=20, allow_redirects=False))
        if r1.status_code not in (301, 302):
            raise RuntimeError(f"authorize 失败 HTTP {r1.status_code}")
        r2 = http_retry(lambda: self.s.get(r1.headers["Location"], timeout=20,
                                           allow_redirects=False))
        m = re.search(r"[?&]token=(\w+)", r2.headers.get("Location", ""))
        if not m:
            raise RuntimeError("考勤 token 获取失败")
        self.token = m.group(1)

    def _call(self, method, path, *, json_body=None):
        self._ensure()
        r = http_retry(lambda: self.s.request(
            method, BASE_URL + path, json=json_body,
            headers={"Authorization": f"Bearer {self.token}"}, timeout=20))
        try:
            d = r.json()
        except ValueError:
            raise RuntimeError(f"考勤接口响应异常 HTTP {r.status_code}")
        if d.get("code") != 200:
            raise RuntimeError(d.get("message") or f"HTTP {r.status_code}")
        return d.get("data")

    def user(self):
        return self._call("GET", "/api/attendance/app-api/getUserInfo")

    def rules(self):
        return self._call("GET", "/api/attendance/app-api/attendance/list") or []

    def today(self):
        return self._call("POST", "/api/attendance/app-api/attendance/todayClockStatus")

    def records(self, days=30):
        end = datetime.date.today()
        start = end - datetime.timedelta(days=days)
        return self._call("POST", "/api/attendance/app-api/attendance/pageForStudent",
                          json_body={"timeLabel": f"近{days}天", "startDate": start.isoformat(),
                                     "endDate": end.isoformat(), "statusLabel": "",
                                     "clockinStatus": None, "pageNo": 1, "pageSize": 10,
                                     "ruleId": None, "ruleLabel": ""}) or {}

    def submit(self, lng, lat):
        return self._call("POST", "/api/attendance/app-api/attendance/judge",
                          json_body={"location": f"{lng},{lat}", "cid": ""})


# ================= 地理编码（地址→经纬度） =================
def geocode(query, city=""):
    """高德(需AMAP_KEY) → OSM Nominatim 兜底"""
    if AMAP_KEY:
        try:
            r = http_retry(lambda: requests.get(
                "https://restapi.amap.com/v3/place/text",
                params={"key": AMAP_KEY, "keywords": query, "offset": 3, **({"city": city} if city else {})},
                headers={"User-Agent": UA}, timeout=12)).json()
            pois = r.get("pois") or []
            if r.get("status") == "1" and pois and "," in pois[0].get("location", ""):
                lng, lat = pois[0]["location"].split(",")
                return float(lng), float(lat), pois[0].get("address") or pois[0]["name"], "高德POI"
        except Exception:
            pass
    r = http_retry(lambda: requests.get(
        "https://nominatim.openstreetmap.org/search",
        params={"q": query, "format": "json", "limit": 1, "accept-language": "zh-CN"},
        headers={"User-Agent": UA}, timeout=15)).json()
    time.sleep(1.1)  # OSM 限速 1s
    if r:
        return float(r[0]["lon"]), float(r[0]["lat"]), r[0].get("display_name", query), "OSM"
    raise RuntimeError(f"无法定位: {query}（配置 AMAP_KEY 可显著提升中文地址精度）")


# ================= CLI =================
ACCOUNTS = []       # [{client, username, customer_name}]
ACTIVE = [None]     # 当前账户


def cur():
    return ACTIVE[0]


def need_login():
    if not cur():
        raise RuntimeError("请先登录（菜单 2）")
    return cur()


def menu_school():
    kw = ask("关键字（全名/学校ID/半名称，回车列全部）: ")
    try:
        items = PortalClient.search_schools(kw)
    except Exception as e:
        return warn(str(e))
    if not items:
        return warn("未找到匹配学校")
    for i, it in enumerate(items[:15], 1):
        print(f"  {i:2}. {it.get('name')}  [{it.get('customerCode')}]")
    pick = ask("选择序号（回车返回）: ")
    if pick.isdigit() and 1 <= int(pick) <= min(15, len(items)):
        it = items[int(pick) - 1]
        print(f"\n  已选择: {it['name']} ({it['customerCode']})  — 登录时直接输入此学校ID即可")


def menu_login():
    cid = ask("学校ID（如 4756，可用菜单1搜索）: ")
    if not cid:
        return
    mode = ask("登录方式 1=账号密码 2=短信验证码 [1]: ") or "1"
    c = PortalClient(customer_code=cid)
    ok, resp = False, {}
    if mode == "2":
        mobile = ask("手机号: ")
        if not mobile:
            return
        print("  正在自动过滑块验证码…")
        try:
            ok2, msg = c.send_sms(mobile)
        except Exception as e:
            return warn(str(e))
        if not ok2:
            return warn(msg)
        info(msg)
        code = ask("验证码: ")
        ok, resp = c.login_sms(mobile, code)
        c.username = mobile
    else:
        user = ask("账号（身份证号/学号）: ")
        pwd = ask("密码: ", password=True)
        if not (user and pwd):
            return warn("账号密码不能为空")
        ok, resp = c.login_password(user, pwd)
        c.username = user
    if not ok:
        return warn(c.login_err(resp))
    ACCOUNTS.append({"c": c})
    ACTIVE[0] = c
    try:
        prof = c.profile()
        print(f"\n  ✔ 登录成功：{prof.get('姓名', c.username)} @ {prof.get('学校', cid)}")
    except Exception:
        print(f"\n  ✔ 登录成功（token 已获取）")


def menu_accounts():
    if not ACCOUNTS:
        return warn("暂无账户")
    for i, a in enumerate(ACCOUNTS, 1):
        tag = " ←当前" if a["c"] is cur() else ""
        print(f"  {i}. {a['c'].username} @ {a['c'].customer_code}{tag}")
    pick = ask("切换到序号（回车返回）: ")
    if pick.isdigit() and 1 <= int(pick) <= len(ACCOUNTS):
        ACTIVE[0] = ACCOUNTS[int(pick) - 1]["c"]
        info(f"已切换: {cur().username}")


def menu_profile():
    try:
        for k, v in need_login().profile().items():
            if v:
                print(f"  {k:　<4}: {v}")
    except Exception as e:
        warn(str(e))


def menu_apps():
    try:
        apps = need_login().apps()
    except Exception as e:
        return warn(str(e))
    if not apps:
        return warn("暂无应用（或未完成实名认证）")
    for i, (name, path) in enumerate(apps, 1):
        print(f"  {i:2}. {name}")
    pick = ask("查看应用的 H5 带凭证链接（序号，回车返回）: ")
    if pick.isdigit() and 1 <= int(pick) <= len(apps):
        name, path = apps[int(pick) - 1]
        print(f"\n  [{name}]\n  {need_login().h5_url(path)}\n")


def menu_messages():
    try:
        cnt, recs = need_login().messages()
    except Exception as e:
        return warn(str(e))
    info(f"未读消息: {cnt}")
    for r in recs[:10]:
        title = r.get("title") or str(r.get("content", ""))[:40]
        print(f"  · {title}  ({r.get('createTime', '')})")


def _att():
    c = need_login()
    if not hasattr(c, "_att"):
        c._att = AttendanceClient(c)
    return c._att


def menu_att_status():
    try:
        a = _att()
        u = a.user()
        print(f"\n  考勤身份: {u.get('username')} @ {u.get('customerName')}")
        rules = a.rules()
        print(f"  考勤规则: {'、'.join(r.get('ruleName', '') for r in rules) or '无'}")
        t = a.today()
        print(f"  今日已打卡: {'是' if t.get('alreadyClockedToday') else '否'}")
        print(f"  状态: {t.get('judgeTipDesc', '-')}")
    except Exception as e:
        warn(str(e))


def menu_att_records():
    try:
        d = _att().records(30)
        recs = d.get("list") or []
        if not recs:
            return info("近30天无打卡记录")
        for r in recs:
            print(f"  · {r.get('clockinDate')} {r.get('clockinTime')} "
                  f"[{r.get('ruleName', '')}] {r.get('clockinStatus', '')} "
                  f"{r.get('clockinLocation', '')}")
    except Exception as e:
        warn(str(e))


LAST_COORDS = [None]   # 会话内记忆上次签到坐标（未到时段重试时直接复用）


def menu_att_checkin():
    try:
        ent = ask("学校/企业名称或地址（回车=复用上次坐标）: ")
        if not ent:
            if LAST_COORDS[0]:
                lng, lat = LAST_COORDS[0]
                print(f"  复用坐标: {lng}, {lat}")
            else:
                return warn("无历史坐标，请输入地址")
        else:
            try:
                lng, lat, addr, src = geocode(ent)
                print(f"  定位({src}): {addr}\n  坐标: {lng}, {lat}")
                if ask("使用此坐标? [Y]/n: ").lower() == "n":
                    lng = float(ask("经度: "))
                    lat = float(ask("纬度: "))
            except Exception as e:
                warn(f"{e}；请手动输入坐标")
                lng = float(ask("经度: "))
                lat = float(ask("纬度: "))
        LAST_COORDS[0] = (lng, lat)
        print("  提交签到…")
        r = _att().submit(lng, lat)
        code = r.get("judgeTipCode")
        if r.get("clockinTime"):
            print(f"  ✔ 打卡成功 {r.get('clockinDate')} {r.get('clockinTime')} "
                  f"[{r.get('ruleName', '')}]")
        else:
            print(f"  服务端判定(code={code}): {r.get('judgeTipDesc', '-')}")
            if code == 2:
                info("坐标已记住：到可打时段后重进本菜单，直接回车复用")
    except Exception as e:
        warn(str(e))


MENU = [
    ("1", "学校搜索（模糊）", menu_school),
    ("2", "登录（密码/短信·自动滑块）", menu_login),
    ("3", "账户切换", menu_accounts),
    ("4", "个人信息", menu_profile),
    ("5", "校园应用 + H5凭证链接", menu_apps),
    ("6", "消息", menu_messages),
    ("7", "考勤状态（查寝）", menu_att_status),
    ("8", "打卡记录（近30天）", menu_att_records),
    ("9", "提交签到（自动定位）", menu_att_checkin),
    ("0", "退出", None),
]


def main():
    print("=" * 56)
    print("  云上校园客户端")
    print("  仅供学习与自有账号使用")
    print("=" * 56)
    while True:
        print()
        for k, label, _ in MENU:
            marker = ""
            if cur() and k in ("4", "5", "6", "7", "8", "9"):
                marker = f"  [{cur().username}]"
            print(f"  {k}. {label}{marker}")
        op = ask("\n选择: ")
        if op == "0":
            print("再见")
            return
        for k, label, fn in MENU:
            if k == op and fn:
                print()
                try:
                    fn()
                except SystemExit:
                    raise
                except Exception as e:
                    warn(f"{e}")
                break


if __name__ == "__main__":
    main()
