#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Muse 报告本地服务（macOS）：一个跑在本机的小 web 应用。

功能：
- 后台每 5 分钟自动从 163 邮箱（IMAP）拉取 Muse 发来的报告邮件，
  HTML 附件（完整版）与正文 HTML（简要）按日期存进 ~/选股报告/<日期>/；
- 有新报告时弹 macOS 通知提醒；
- 浏览器打开 http://127.0.0.1:8765 就是索引页：按日期列出全部报告，
  未读带红点、页面每分钟自动刷新，点开即看（本地打开，表格排序、
  整行点击跳经典版等交互完整）。
只用 Python 标准库；v98 起监听 0.0.0.0（本机 127.0.0.1 与局域网 IP 均可访问）。
v100：抓文章时，作者为「晨间复盘专栏」（纪律线作者）的文章自动归入收藏
分类「纪律」（grab_article 给 entry 预置 fav="纪律"），其余不变。
v101：纪律分类文章自动邮件推送——抓取保存并归入「纪律」后，把落盘
HTML 全文作附件、用本机 163 凭据（SMTP）推到 配置的推送邮箱；
服务启动时与每次新抓取后补扫未推送/失败的（存量全量回填、按发表
时间升序），状态存 reports 根目录 discipline_push_state.json；列表行与
文章页显示推送状态小字。config 开关 discipline_push_enabled（默认开）。
v104：走强名单自动写入 muse 分组本地文件（买点/黄线邮件末尾段，隔日首写先清空）。
v105：星球帖子邮件桥推送（逻辑线用）——新抓星球帖纯文本入队，整批打包
jsonl 附件经本机 163 SMTP 推到 配置的推送邮箱（复用文章推送桥发送方式）；
上线首轮把今天已抓帖子补推一次，存量不补；交易时段星球拉取改每 10 分钟。
config 开关 zsxq_push_enabled（默认开）；图片不同步，附件只记文件名和大小。
v106：开盘啦页容器宽度 1280→1600px，与报告页一致（用户 2026-12-17 定）。
v107：健康页加「星球投喂」行（逻辑线邮件桥累计/上次推送/待推送，用户 2026-12-17 点名）。
v124：健康页加七行（用户 2026-12-19 点名）——m1/m2 刷新状态（上次刷新/
缺数据只数/MA5 缓存覆盖）、磁盘剩余空间、东财云同步上次成功、服务运行
时长、订阅源 Clash 导入上次结果、东财/Hammerspoon 进程、Tailscale 组网
状态；健康行支持黄灯。
v108：外网地址变更邮件改全量信息——双隧道地址＋内网地址＋内外网密码设置（外网登录/设置页/浏览器页/natapp 访问）一封写全（用户 2026-12-17 点名）。
v103：修 v102 /grab 路由 qs 未定义致抓取失败。
v121：半自动更新（用户 2026-12-18 定）——识别主题「报告服务更新 vNNN」
邮件，附件 zip 经正文 SHA256 校验后页面顶部提示，点立即更新备份旧版、
替换重启，60 秒未恢复自动回滚；设置开关 update_enabled 默认开。
v102：手机可用——抓文章加粘贴链接面板（留空仍用 Mac 剪贴板）；
非本机访问点报告直接在本页打开，不再走 /popout 在 Mac 上弹窗。
"""
import base64
import email
import email.policy
import hashlib
import imaplib
import json
import os
import plistlib
import re
import shutil
import smtplib
import sqlite3
import tempfile
import subprocess
import sys
import threading
import time
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from html.parser import HTMLParser
from urllib.parse import unquote, urlparse, parse_qs, quote, urljoin, urlencode
import urllib.request
import zipfile

LOCAL_TZ = timezone(timedelta(hours=8))  # 报告日期/时间一律按北京时间

APP_DIR = os.path.expanduser("~/Library/Application Support/MuseMailReports")
CONFIG_PATH = os.path.join(APP_DIR, "config.json")
STATE_PATH = os.path.join(APP_DIR, "state.json")
PENDING_OPEN_PATH = os.path.join(APP_DIR, "pending-open.json")
PENDING_OPEN_TTL = 1800  # 通知待开项未被壳消费时，30 分钟自动作废
LOG_PATH = os.path.expanduser("~/Library/Logs/muse-mailreports.log")
PORT = 8765
VERSION = 124  # v121 起维护，半自动更新版本比较用
_BOOT_TS = time.time()  # v124：健康页运行时长用（模块加载时记）

CFG = {}

# ---------------- v122：燕郊天气（主页日期行） ----------------
_WX_CACHE = {"ts": 0, "txt": ""}
_WX_CODE = {0:"晴",1:"晴间多云",2:"多云",3:"阴",45:"雾",48:"雾凇",51:"毛毛雨",53:"毛毛雨",55:"毛毛雨",56:"冻毛毛雨",57:"冻毛毛雨",61:"小雨",63:"中雨",65:"大雨",66:"冻雨",67:"冻雨",71:"小雪",73:"中雪",75:"大雪",77:"雪粒",80:"阵雨",81:"阵雨",82:"暴雨",85:"阵雪",86:"阵雪",95:"雷阵雨",96:"雷阵雨伴冰雹",99:"雷阵雨伴冰雹"}
_WX_DIR = ["北风","东北风","东北风","东风","东南风","东南风","南风","西南风","西南风","西风","西北风","西北风"]
def _yanjiao_weather():
    """燕郊当前天气（Open-Meteo，缓存30分钟，失败回旧值/空）。"""
    now_ts = time.time()
    if _WX_CACHE["txt"] and now_ts - _WX_CACHE["ts"] < 600:
        return _WX_CACHE["txt"]
    try:
        url = ("https://api.open-meteo.com/v1/forecast?latitude=39.94"
               "&longitude=116.81&current=temperature_2m,weather_code,"
               "wind_speed_10m,wind_direction_10m&timezone=Asia%2FShanghai")
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=8) as r:
            cur = json.loads(r.read().decode("utf-8"))["current"]
        temp = round(cur["temperature_2m"])
        desc = _WX_CODE.get(cur["weather_code"], "")
        kmh = cur["wind_speed_10m"]
        lvl = 0
        for i, lim in enumerate([1,6,12,20,29,39,50,62,75,89,103,118]):
            if kmh >= lim: lvl = i
        wdir = _WX_DIR[int((cur["wind_direction_10m"] % 360) / 30) % 12]
        txt = f"燕郊 {desc} {temp}°C {wdir}{lvl}级"
        _WX_CACHE.update(ts=now_ts, txt=txt)
        return txt
    except Exception:
        return _WX_CACHE["txt"]

LOCK = threading.Lock()


def log(msg):
    line = f"{datetime.now():%Y-%m-%d %H:%M:%S} {msg}"
    try:
        os.makedirs(os.path.dirname(LOG_PATH), exist_ok=True)
        with open(LOG_PATH, "a", encoding="utf-8") as fh:
            fh.write(line + "\n")
    except OSError:
        pass
    print(line, flush=True)


def load_json(path, default):
    try:
        with open(path, encoding="utf-8") as fh:
            return json.load(fh)
    except (OSError, ValueError):
        return default


def save_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
    os.replace(tmp, path)


# ---------------- v121：半自动更新（邮件通道） ----------------
_UPDATE_RE = re.compile(r"^报告服务更新 v(\d+)\s*$")
_UPDATE_LOCK = threading.Lock()


def _update_dir():
    d = os.path.join(APP_DIR, "updates")
    os.makedirs(d, exist_ok=True)
    return d


def _update_state_path():
    return os.path.join(_update_dir(), "state.json")


def _update_state():
    return load_json(_update_state_path(), {}) or {}


def _save_update_state(st):
    save_json(_update_state_path(), st)


def _handle_update_mail(msg, subject):
    """识别更新邮件：主题格式+正文 SHA256+附件 zip 三对才标记可用。
    返回 True 表示已处理（不进报告列表）。"""
    m = _UPDATE_RE.match(subject.strip())
    if not m:
        return False
    ver = int(m.group(1))
    if not _load_settings().get("update_enabled", True):
        log(f"半自动更新已关闭，忽略更新邮件 v{ver}")
        return True
    if ver <= VERSION:
        log(f"更新邮件 v{ver} 不高于当前 v{VERSION}，忽略")
        return True
    text = ""
    zip_payload = None
    for part in msg.walk():
        fname = (part.get_filename() or "").strip()
        if fname.lower() == f"update-v{ver}.zip":
            zip_payload = part.get_payload(decode=True) or b""
        elif part.get_content_type() == "text/plain" \
                and "attachment" not in str(
                    part.get("Content-Disposition") or ""):
            text += _decode_text(part.get_payload(decode=True) or b"") + "\n"
    sha_m = re.search(r"\b[0-9a-fA-F]{64}\b", text)
    if not zip_payload or not sha_m:
        log(f"更新邮件 v{ver} 缺附件或校验码，拒绝")
        _save_update_state({"status": "rejected", "version": ver,
                            "error": "缺附件或校验码"})
        return True
    want = sha_m.group(0).lower()
    got = hashlib.sha256(zip_payload).hexdigest()
    if got != want:
        log(f"更新邮件 v{ver} SHA256 校验失败，拒绝")
        _save_update_state({"status": "rejected", "version": ver,
                            "error": "SHA256 校验失败"})
        return True
    notes = "\n".join(
        ln.strip() for ln in text.splitlines()
        if ln.strip() and want not in ln.lower()
        and "sha256" not in ln.lower())[:500]
    zpath = os.path.join(_update_dir(), f"update-v{ver}.zip")
    with open(zpath, "wb") as fh:
        fh.write(zip_payload)
    _save_update_state({"status": "available", "version": ver,
                        "notes": notes, "zip": zpath, "sha256": want,
                        "dismissed_until": 0})
    log(f"新版本 v{ver} 已就绪待更新：{notes[:80]}")
    try:
        notify("Muse 报告服务 · 有新版本",
               f"v{ver} 已就绪，打开报告页面点立即更新")
    except Exception:
        pass
    return True


def _update_banner_html():
    if not _load_settings().get("update_enabled", True):
        return ""
    st = _update_state()
    ver = int(st.get("version") or 0)
    if st.get("status") != "available" or ver <= VERSION:
        return ""
    if float(st.get("dismissed_until") or 0) > time.time():
        return ""
    notes = _esc(st.get("notes") or "")
    return (
        '<div id="updbar" style="margin:12px 22px 0;padding:12px 16px;'
        'background:#fff7e6;border:1px solid #f0c36d;border-radius:14px;'
        'display:flex;gap:12px;align-items:center;flex-wrap:wrap">'
        f'<b>🔄 有新版本 v{ver}</b>'
        f'<span style="color:#41546e;flex:1;min-width:200px">{notes}</span>'
        '<button id="updbtn" onclick="applyUpdate()" style="padding:8px 18px;'
        'border:none;border-radius:14px;background:#b45309;color:#fff;'
        'font-weight:bold;cursor:pointer">立即更新</button>'
        '<button onclick="dismissUpdate()" style="padding:8px 14px;'
        'border:1px solid #c8d2dd;border-radius:14px;background:#fff;'
        'cursor:pointer">稍后</button>'
        '<span id="updmsg" style="color:#b45309"></span></div>'
        '<script>'
        'function dismissUpdate(){fetch("/update/dismiss",{method:"POST"})'
        '.then(function(){document.getElementById("updbar").style.display'
        '="none";});}'
        'function applyUpdate(){'
        'var btn=document.getElementById("updbtn");btn.disabled=true;'
        'btn.textContent="更新中…";'
        'var msg=document.getElementById("updmsg");'
        'fetch("/update/apply",{method:"POST"}).then(function(r){'
        'return r.json();}).then(function(d){'
        'if(!d.ok){msg.textContent="更新失败："+(d.error||"未知");'
        'btn.disabled=false;btn.textContent="立即更新";return;}'
        'msg.textContent="已替换，服务重启中…";'
        f'var target={ver},t0=Date.now();'
        '(function poll(){'
        'fetch("/update/status").then(function(r){return r.json();})'
        '.then(function(s){'
        'if(s.version===target){msg.textContent="✅ 更新成功 v"+target;'
        'setTimeout(function(){location.reload();},800);return;}'
        'if(Date.now()-t0>60000){msg.textContent='
        '"⚠️ 60 秒未恢复，已自动回滚旧版";return;}'
        'setTimeout(poll,2000);})'
        '.catch(function(){'
        'if(Date.now()-t0>60000){msg.textContent='
        '"⚠️ 60 秒未恢复，已自动回滚旧版";return;}'
        'setTimeout(poll,2000);});})();'
        '}).catch(function(e){msg.textContent="更新请求失败："+e;'
        'btn.disabled=false;btn.textContent="立即更新";});}'
        '</script>')


def _apply_update():
    """备份→校验解包→原子替换→重启；看门狗 45 秒未见新版自动回滚。"""
    if not _UPDATE_LOCK.acquire(blocking=False):
        return {"ok": False, "error": "更新进行中"}
    try:
        st = _update_state()
        ver = int(st.get("version") or 0)
        if st.get("status") != "available" or ver <= VERSION:
            return {"ok": False, "error": "没有可用更新"}
        zpath = st.get("zip") or ""
        with open(zpath, "rb") as fh:
            blob = fh.read()
        if hashlib.sha256(blob).hexdigest() != st.get("sha256"):
            return {"ok": False, "error": "更新包校验失败"}
        import io
        with zipfile.ZipFile(io.BytesIO(blob)) as zf:
            member = next((n for n in zf.namelist()
                           if os.path.basename(n) == f"app-v{ver}.py"),
                          None)
            if not member:
                return {"ok": False, "error": f"包内缺 app-v{ver}.py"}
            src = zf.read(member)
        compile(src.decode("utf-8"), f"app-v{ver}.py", "exec")
        vm = re.search(rb"^VERSION\s*=\s*(\d+)", src, re.M)
        if not vm or int(vm.group(1)) != ver:
            return {"ok": False, "error": "包内版本号与邮件不一致"}
        app_py = os.path.join(APP_DIR, "app.py")
        backup = os.path.join(
            APP_DIR,
            f"app.py.bak-{datetime.now(LOCAL_TZ):%Y%m%d}-pre-v{ver}")
        if os.path.exists(backup):
            backup += f"-{datetime.now(LOCAL_TZ):%H%M%S}"
        shutil.copy2(app_py, backup)
        tmp = app_py + ".tmp-update"
        with open(tmp, "wb") as fh:
            fh.write(src)
        os.replace(tmp, app_py)
        st.update({"status": "restarting", "backup": backup})
        _save_update_state(st)
        # 看门狗：独立进程，45 秒后新版没起来就回滚并重启
        watch = os.path.join(_update_dir(), "rollback-watch.sh")
        with open(watch, "w", encoding="utf-8") as fh:
            fh.write(
                "#!/bin/bash\n"
                "sleep 45\n"
                f'if curl -s -m 5 http://127.0.0.1:{PORT}/update/status '
                f"| grep -q '\"version\": {ver}'; then exit 0; fi\n"
                f'cp "{backup}" "{app_py}"\n'
                'PLIST="$HOME/Library/LaunchAgents/'
                'com.muse.mailreports.plist"\n'
                'launchctl kickstart -k "gui/$(id -u)/'
                'com.muse.mailreports" 2>/dev/null || '
                '{ launchctl unload "$PLIST"; launchctl load "$PLIST"; }\n')
        os.chmod(watch, 0o755)
        subprocess.Popen(["/bin/bash", watch],
                         stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL,
                         start_new_session=True)

        def _restart():
            time.sleep(0.8)
            r = subprocess.run(
                ["launchctl", "kickstart", "-k",
                 f"gui/{os.getuid()}/com.muse.mailreports"],
                capture_output=True, timeout=20)
            if r.returncode != 0:
                plist = os.path.expanduser(
                    "~/Library/LaunchAgents/com.muse.mailreports.plist")
                subprocess.run(["launchctl", "unload", plist],
                               capture_output=True, timeout=20)
                subprocess.run(["launchctl", "load", plist],
                               capture_output=True, timeout=20)
        threading.Thread(target=_restart, daemon=True).start()
        log(f"半自动更新 v{ver}：已替换 app.py（备份 {backup}），重启中")
        return {"ok": True, "version": ver}
    except Exception as exc:
        log(f"半自动更新失败：{exc}")
        return {"ok": False, "error": str(exc)[:200]}
    finally:
        _UPDATE_LOCK.release()


def reports_root():
    return os.path.expanduser(CFG.get("reports_dir", "~/选股报告"))


def manifest_path():
    return os.path.join(reports_root(), "manifest.json")


_MANIFEST_CACHE = [0, None]


def load_manifest():
    # v104aw 性能：清单按 mtime 缓存，避免每请求读盘解析
    try:
        mt = os.path.getmtime(manifest_path())
    except OSError:
        mt = 0
    if _MANIFEST_CACHE[1] is not None and _MANIFEST_CACHE[0] == mt:
        return _MANIFEST_CACHE[1]
    data = load_json(manifest_path(), [])
    _MANIFEST_CACHE[0] = mt
    _MANIFEST_CACHE[1] = data
    return data


def save_manifest(m):
    save_json(manifest_path(), m)
    _MANIFEST_CACHE[0] = 0
    _MANIFEST_CACHE[1] = None


def _src_stored_stem(rel):
    """存盘相对路径 → 待匹配文件干：剥开头的 HHMM_ 时间前缀与结尾
    的 -正文（存盘命名见 process_message），其余原样。"""
    st = os.path.splitext(os.path.basename(rel))[0]
    st = re.sub(r"^\d{4}_", "", st)
    if st.endswith("-正文"):
        st = st[:-3]
    return st


_SRC_KEEP = re.compile(r"[0-9a-z\u4e00-\u9fff]")


def _src_norm(s):
    """归一化：只保留数字/小写字母/汉字，数字组去前导零后拼接。"""
    out = []
    for tok in re.findall(r"\d+|[^\d]", (s or "").lower()):
        if tok.isdigit():
            out.append(tok.lstrip("0") or "0")
        elif _SRC_KEEP.match(tok):
            out.append(tok)
    return "".join(out)


def _src_date_key(s):
    """串中 2026-11-10 / 20261110 形式的日期 → "20261110"，无则 ""。"""
    m = re.search(r"(20\d{2})[-/]?(\d{1,2})[-/]?(\d{1,2})", s or "")
    if not m:
        return ""
    return "%s%02d%02d" % (m.group(1), int(m.group(2)), int(m.group(3)))


def _src_head(s):
    """刊头：归一化口径下第一个数字之前的部分（如 盘中滚动）。"""
    out = []
    for ch in (s or "").lower():
        if ch.isdigit():
            break
        if _SRC_KEEP.match(ch):
            out.append(ch)
    return "".join(out)


def _src_session(s, date_key=""):
    """会话号签名：数字组去前导零、剔除日期组后顺序拼接。

    盘中滚动-2026-11-10-0935 与存盘主题里的 9-35 都归到 "935"。
    """
    groups = [g.lstrip("0") or "0" for g in re.findall(r"\d+", s or "")]
    if date_key:
        y = date_key[:4]
        mo = str(int(date_key[4:6]))
        d = str(int(date_key[6:8]))
        hit = False
        for i in range(len(groups) - 2):
            if groups[i:i + 3] == [y, mo, d]:
                del groups[i:i + 3]
                hit = True
                break
        if not hit and date_key in groups:
            groups.remove(date_key)
    return "".join(groups)


def _src_hint_minutes(hint):
    """hint 里「（10:12 发）」的发送时刻 → 分钟数，无则 None。"""
    m = re.search(r"(\d{1,2}):(\d{2})\s*发", hint or "")
    return int(m.group(1)) * 60 + int(m.group(2)) if m else None


def _srclink_match(name, hint=""):
    """按来源 .md 文件干在 manifest 里找报告，返回相对路径或 ""。

    存盘名与文件干差异很大（HHMM_ 时间前缀、主题被 sanitize、
    9:35 写成 9-35），故先各自归一化再分层匹配：T1 归一化全等
    → T2 互含 → T3 刊头+日期+会话号 → T4 刊头+日期兜底（full
    优先、再与 hint 发送时刻最近）。每层内 full 优先于 body、
    同类取条目 time 最晚。候选先按日期与 name 一致过滤。
    """
    with LOCK:
        entries = load_manifest()
    n_date = _src_date_key(name)
    # 来源表里开盘确认的文件干是英文 open-confirm-YYYY-MM-DD
    n_head = ("开盘确认" if name.lower().startswith("open-confirm")
              else _src_head(name))
    n_norm = _src_norm(name)
    n_sess = _src_session(name, n_date)
    if not n_sess and hint:
        head_part = re.split(r"[（(]", hint, 1)[0]
        n_sess = _src_session(head_part, n_date)
    hint_min = _src_hint_minutes(hint)
    cands = []
    for e in entries:
        t = re.match(r"(\d{1,2}):(\d{2})", e.get("time") or "")
        emin = int(t.group(1)) * 60 + int(t.group(2)) if t else -1
        for key in ("full", "body"):
            rel = e.get(key)
            if not rel:
                continue
            stem = _src_stored_stem(rel)
            c_date = (_src_date_key(stem)
                      or _src_date_key(e.get("date") or ""))
            if n_date and c_date != n_date:
                continue
            cands.append({"rel": rel, "full": key == "full",
                          "emin": emin, "norm": _src_norm(stem),
                          "head": _src_head(stem),
                          "sess": _src_session(stem, c_date or n_date)})

    def by_full_time(c):
        return (0 if c["full"] else 1, -c["emin"])

    tier = [c for c in cands if n_norm and c["norm"] == n_norm]
    if tier:
        return sorted(tier, key=by_full_time)[0]["rel"]
    tier = [c for c in cands if n_norm and c["norm"]
            and (n_norm in c["norm"] or c["norm"] in n_norm)]
    if tier:
        return sorted(tier, key=by_full_time)[0]["rel"]

    def head_ok(c):
        a, b = n_head, c["head"]
        return bool(a) and bool(b) and (
            a == b or a.startswith(b) or b.startswith(a))

    tier = [c for c in cands if head_ok(c) and c["sess"] == n_sess]
    if tier:
        return sorted(tier, key=by_full_time)[0]["rel"]
    tier = [c for c in cands if head_ok(c)]
    if tier:
        if hint_min is not None:
            tier.sort(key=lambda c: (0 if c["full"] else 1,
                                     abs(c["emin"] - hint_min),
                                     -c["emin"]))
        else:
            tier.sort(key=by_full_time)
        return tier[0]["rel"]
    return ""


def sanitize(name, fallback="report"):
    name = re.sub(r'[\\/:*?"<>|\s]+', "-", (name or "").strip())
    return name.strip("-.")[:80] or fallback


FETCH_STATE = {"running": False, "new": None, "ts": 0}


def trigger_fetch():
    if FETCH_STATE["running"]:
        return False
    FETCH_STATE["running"] = True

    def _run():
        try:
            FETCH_STATE["new"] = len(fetch_once(manual=True, cap=20))
        except Exception:
            FETCH_STATE["new"] = -1
        FETCH_STATE["ts"] = time.time()
        FETCH_STATE["running"] = False

    threading.Thread(target=_run, daemon=True).start()
    return True


NOTIFY_STAY_SEC = 20  # 通知横幅停留约 20 秒（2026-11-10 用户定）
NOTIFY_HELPER = os.path.join(
    APP_DIR, "NotifyOpen.app", "Contents", "MacOS", "NotifyOpen")


def _report_view_url(e):
    """新报告条目 → 直达该报告的站内地址（/view 是正常页面；
    文件已不存在时退回报告列表，点了一定有正常页面、绝不落空）。"""
    rel = e.get("full") or e.get("body") or ""
    if rel and os.path.isfile(os.path.join(reports_root(), rel)):
        return "/view?f=" + quote(rel, safe="")
    return "/report"


def notify(title, text, url=None):
    """macOS 通知（v79）：优先自带 helper NotifyOpen——点通知打开
    url 指向的页面（新报告直达 /view、报警类去 /settings），横幅
    停留约 20 秒自动消失；helper 不在（没编出来）或启动失败时退回
    osascript 老通知（点它只会打开 Script Editor，但至少弹得出）。
    url 只许传站内正常页面路径，绝不能是 /jump、/fs 等动作地址
    （点完会把动作地址记成恢复地址、反复执行，v53 教训）。"""
    page = url or "/report"
    if page.startswith("/"):
        page = f"http://127.0.0.1:{PORT}" + page
    if os.path.isfile(NOTIFY_HELPER):
        try:
            subprocess.Popen(
                [NOTIFY_HELPER, "-title", str(title), "-text", str(text),
                 "-url", page, "-timeout", str(NOTIFY_STAY_SEC)],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return
        except Exception:
            pass

    def esc(s):
        return s.replace("\\", "\\\\").replace('"', '\\"')
    try:
        subprocess.run(
            ["osascript", "-e",
             f'display notification "{esc(text)}" with title "{esc(title)}"'],
            timeout=10, capture_output=True)
    except Exception:
        pass


# ---------------- 通知点击直达·待开通道（v90） ----------------
# v84/v88 靠 hammerspoon://openreports?f=… 带参唤窗事件传报告路径，
# 用户 2026-11-11 21:00 实测：带参事件在他机器上没被处理——只把
# 窗口切到前台，壳里不开那份报告的标签（无参唤窗是好的，Dock 启动
# 器一直在用）。v90 不再依赖带参事件，改走待开通道：
#   点击方（通知 helper）先把待开项登记到本服务（/pending-open/set；
#   服务不可达时 helper 直写 PENDING_OPEN_PATH 文件兜底，格式一致），
#   再发无参 openreports 只负责唤窗；壳（/shell）轮询
#   /pending-open/take 消费待开项、用壳自己的 openTab 开标签。
# 待开文件是单一事实源：set 写它、take 读它即删（一次性）；
# 壳没开着时待开项留存，下次壳打开立即被消费；超 TTL 自动作废。
_PENDING_OPEN_PAGES = (
    "/report", "/settings", "/home", "/favs", "/history", "/search",
    "/kpl", "/news", "/zt", "/top", "/hot", "/art", "/zsxq")


def _pending_open_clean(obj):
    """校验待开项：合法返回净化后的 {"f": rel} / {"u": path}，
    不合法返回 None。set 与 take 都过这道（take 再验一次：待开
    文件可能由 helper 兜底直写、未经服务端校验，文件也可能已被
    移走）。f 口径与 /popout、/reveal 一致：reports 根内、文件
    存在、.html 结尾。u 只许白名单页面路径，动作端点一律拒绝。"""
    if not isinstance(obj, dict):
        return None
    f = obj.get("f") or ""
    if f:
        if not isinstance(f, str):
            return None
        root = os.path.realpath(reports_root())
        target = os.path.realpath(os.path.join(root, f))
        if target.startswith(root) and os.path.isfile(target) \
                and target.endswith(".html"):
            return {"f": f}
        return None
    u = obj.get("u") or ""
    if u:
        if not isinstance(u, str) or not u.startswith("/") \
                or u.startswith("//"):
            return None
        if u.split("?", 1)[0] in _PENDING_OPEN_PAGES:
            return {"u": u}
        return None
    return None


def _pending_open_store(obj):
    with LOCK:
        save_json(PENDING_OPEN_PATH, dict(obj, ts=time.time()))


def _pending_open_take():
    """取走待开项（读到即清）；没有/过期/不合法都返回 None。"""
    with LOCK:
        obj = load_json(PENDING_OPEN_PATH, None)
        try:
            os.remove(PENDING_OPEN_PATH)
        except OSError:
            pass
    if not isinstance(obj, dict):
        return None
    ts = obj.get("ts") or 0
    if not isinstance(ts, (int, float)) \
            or time.time() - ts > PENDING_OPEN_TTL:
        return None
    return _pending_open_clean(obj)


# ---------------- 抓取 ----------------

def send_imap_id(conn):
    """163 邮箱要求客户端报一次 ID，否则可能以 Unsafe Login 拒绝。"""
    try:
        imaplib.Commands["ID"] = ("AUTH", "SELECTED")
        conn._simple_command(
            "ID", '("name" "muse-mailreports" "version" "1.0" "vendor" "muse")')
        conn._untagged_response("OK", [None], "ID")
    except Exception:
        pass


# 每日免费节点订阅邮件（daily-sub-email-v2）：主题「每日订阅 YYYY-MM-DD」，
# 正文是纯文本一两句、订阅链接全在 daily-sub-<日期>.txt 附件里，没有任何
# HTML 部分——老逻辑只认 HTML，这类邮件进不了列表。识别口径＝主题特征
# ＋带 .txt 附件双条件命中，命中后把正文与附件各转成一个 HTML 页存下，
# 走既有列表/搜索/已读/收藏机制（邮件本身与发送任务一概不改）。
_SUB_MAIL_RE = re.compile(r"^\s*每日订阅\s+20\d{2}-\d{2}-\d{2}")
_URL_RE = re.compile(r"https?://[^\s<>\"'，。；、）】]+")


def _decode_text(payload):
    for enc in ("utf-8", "gbk"):
        try:
            return payload.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
    return payload.decode("utf-8", errors="replace")


def _text_page_html(title, text):
    """纯文本 → 可看的 HTML 页：先把 http 链接提出来占位、转义其余文本，
    再把链接还原成可点的 <a>，整体按 pre-wrap 原样排版（含换行）。"""
    urls = []

    def _grab(m):
        urls.append(m.group(0))
        return f"\x00{len(urls) - 1}\x00"

    body = _esc(_URL_RE.sub(_grab, text))
    body = re.sub(
        r"\x00(\d+)\x00",
        lambda m: (f'<a href="{_esc(urls[int(m.group(1))])}">'
                   f'{_esc(urls[int(m.group(1))])}</a>'),
        body)
    return ("<!DOCTYPE html>\n<html><head><meta charset=\"utf-8\">"
            f"<title>{_esc(title)}</title></head>"
            '<body style="font-family:sans-serif;font-size:16px;'
            'line-height:1.8;padding:20px 26px;max-width:1100px;'
            'margin:0 auto;">'
            '<div style="white-space:pre-wrap;word-break:break-all;">'
            f"{body}</div></body></html>")


def process_message(msg, done):
    """把一封邮件的 HTML 存进 <日期>/ 目录，返回 manifest 条目或 None。"""
    mid = (msg["Message-ID"] or "").strip()
    if mid and mid in done:
        return None
    subject = str(msg["Subject"] or "（无主题）")
    if _UPDATE_RE.match(subject.strip()):
        _handle_update_mail(msg, subject)
        return None
    raw_dt = msg["Date"].datetime if msg["Date"] else None
    dt = raw_dt.astimezone(LOCAL_TZ) if raw_dt else datetime.now(LOCAL_TZ)
    date_s, time_s = f"{dt:%Y-%m-%d}", f"{dt:%H:%M}"
    day_dir = os.path.join(reports_root(), date_s)
    entry = {"id": mid or f"{date_s}-{time_s}-{subject}",
             "date": date_s, "time": time_s, "subject": subject,
             "full": None, "body": None, "read": False}
    sub_txts = []       # 订阅邮件的 .txt 附件候选 [(文件名, payload)]
    html_texts = []     # v104：HTML 部分原文（走强名单自动入 muse 用）
    sub_text = None     # 订阅邮件的纯文本正文 payload
    for part in msg.walk():
        ctype = part.get_content_type()
        disp = str(part.get("Content-Disposition") or "")
        fname = (part.get_filename() or "").strip()
        low = fname.lower()
        if low.endswith(".html") or low.endswith(".htm"):
            payload = part.get_payload(decode=True) or b""
            os.makedirs(day_dir, exist_ok=True)
            stem = fname[:-5] if low.endswith(".html") else fname[:-4]
            rel = (f"{date_s}/{time_s.replace(':', '')}"
                   f"_{sanitize(stem)}.html")
            with open(os.path.join(reports_root(), rel), "wb") as fh:
                fh.write(payload)
            entry["full"] = rel
            html_texts.append(payload.decode("utf-8", errors="replace"))
        elif ctype == "text/html" and "attachment" in disp:
            # 附件形态的 HTML 却读不到文件名：旧逻辑会把它整段丢掉，
            # 只剩正文简要（2026-11-08 晚间消息汇总实测中招）。
            # 用主题合成文件名照样存成完整版。
            payload = part.get_payload(decode=True) or b""
            if len(payload) < 200:
                continue
            os.makedirs(day_dir, exist_ok=True)
            rel = (f"{date_s}/{time_s.replace(':', '')}"
                   f"_{sanitize(subject)}-附件.html")
            with open(os.path.join(reports_root(), rel), "wb") as fh:
                fh.write(payload)
            entry["full"] = rel
        elif ctype == "text/html" and "attachment" not in disp:
            payload = part.get_payload(decode=True) or b""
            if len(payload) < 200:
                continue
            os.makedirs(day_dir, exist_ok=True)
            rel = f"{date_s}/{time_s.replace(':', '')}_{sanitize(subject)}-正文.html"
            with open(os.path.join(reports_root(), rel), "wb") as fh:
                fh.write(payload)
            entry["body"] = rel
            html_texts.append(payload.decode("utf-8", errors="replace"))
        elif low.endswith(".txt") and "attachment" in disp:
            # 先收着，循环后按订阅邮件口径统一判定（普通报告不走这条）
            sub_txts.append((fname, part.get_payload(decode=True) or b""))
        elif ctype == "text/plain" and "attachment" not in disp:
            if sub_text is None:
                sub_text = part.get_payload(decode=True) or b""
    if not entry["full"] and not entry["body"] and sub_txts \
            and _SUB_MAIL_RE.match(subject):
        # 每日订阅邮件（无 HTML 部分）：正文转正文页、.txt 附件转完整版页
        fname, payload = next(
            ((f, p) for f, p in sub_txts
             if f.lower().startswith("daily-sub")), sub_txts[0])
        os.makedirs(day_dir, exist_ok=True)
        if sub_text:
            rel = (f"{date_s}/{time_s.replace(':', '')}"
                   f"_{sanitize(subject)}-正文.html")
            with open(os.path.join(reports_root(), rel), "w",
                      encoding="utf-8") as fh:
                fh.write(_text_page_html(subject,
                                         _decode_text(sub_text)))
            entry["body"] = rel
        stem = os.path.splitext(fname)[0]
        rel = (f"{date_s}/{time_s.replace(':', '')}"
               f"_{sanitize(stem)}.html")
        with open(os.path.join(reports_root(), rel), "w",
                  encoding="utf-8") as fh:
            fh.write(_text_page_html(fname, _decode_text(payload)))
        entry["full"] = rel
        # v104af（2026-12-16 用户定）：订阅链接存最新一份，
        # 报告服务「节点」页直接看/复制
        try:
            _urls = re.findall(r"https?://[^\s\"'<>]+",
                               _decode_text(payload))
            with open(os.path.join(APP_DIR, "nodes-latest.json"),
                      "w", encoding="utf-8") as fh:
                json.dump({"date": date_s, "time": time_s,
                           "subject": subject, "urls": _urls}, fh,
                          ensure_ascii=False)
        except Exception:
            pass
    if "补写" in subject:
        # 补写邮件只触发 muse/m2 写入与云同步，不进报告列表
        try:
            _auto_muse_lists(html_texts, date_s, subject)
        except Exception:
            pass
        return None
    if entry["full"] or entry["body"]:
        # v104：正式名单＋走强名单自动写入 muse 分组文件
        # （2026-12-16 用户定：所有的正式名单都进 muse 池）
        try:
            _auto_muse_lists(html_texts, date_s, subject)
        except Exception:
            pass
        return entry
    return None



def _clipboard_text():
    try:
        r = subprocess.run(["pbpaste"], capture_output=True, timeout=5)
        return r.stdout.decode("utf-8", errors="replace")
    except Exception:
        return ""


_ART_JUNK = ("script", "style", "noscript", "iframe", "form", "button",
             "input", "select", "textarea", "svg", "canvas", "video",
             "audio", "header", "footer", "nav", "aside")



_VOID_TAGS = {"img", "br", "hr", "input", "meta", "link", "area",
              "base", "col", "embed", "source", "track", "wbr"}
_SKIP_TAGS = {"script", "style", "noscript", "iframe", "form", "button",
              "select", "textarea", "svg", "canvas", "video", "audio",
              "header", "footer", "nav", "aside"}
_JUNK_RE = re.compile(
    r"(nav|menu|header|footer|sidebar|breadcrumb|login|share|"
    r"recommend|related|rank|advert|banner|toolbar|pagination|"
    r"pagebar|tuijian|guanzhu)", re.I)
_TS_RE = re.compile(
    r"20\d\d[-/.]\d\d?[-/.]\d\d?(?:\s+\d\d?:\d\d)?"
    r"|\d\d?-\d\d?\s+\d\d?:\d\d")


class _Node:
    __slots__ = ("tag", "attrs", "children", "parent")

    def __init__(self, tag, attrs, parent):
        self.tag = tag
        self.attrs = attrs
        self.children = []
        self.parent = parent


class _Dom(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = _Node("root", {}, None)
        self.stack = [self.root]

    def handle_starttag(self, tag, attrs):
        n = _Node(tag, dict(attrs), self.stack[-1])
        self.stack[-1].children.append(n)
        if tag not in _VOID_TAGS:
            self.stack.append(n)

    def handle_startendtag(self, tag, attrs):
        self.stack[-1].children.append(
            _Node(tag, dict(attrs), self.stack[-1]))

    def handle_endtag(self, tag):
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        if data:
            self.stack[-1].children.append(data)


def _walk(node):
    yield node
    for c in node.children:
        if isinstance(c, _Node):
            yield from _walk(c)


def _text_of(node):
    parts = []
    for c in node.children:
        if isinstance(c, str):
            parts.append(c)
        else:
            parts.append(_text_of(c))
    return "".join(parts)


def _link_text_len(node):
    total = 0
    for n in _walk(node):
        if n.tag == "a":
            total += len(_text_of(n).strip())
    return total


def _cls(node):
    return node.attrs.get("class") or ""


def _tokens(node):
    return _cls(node).split()


def _serialize(node, base_url):
    out = []
    for c in node.children:
        if isinstance(c, str):
            out.append(c.replace("&", "&amp;").replace("<", "&lt;")
                       .replace(">", "&gt;"))
            continue
        if c.tag in _SKIP_TAGS:
            continue
        toks = _tokens(c)
        if "comment-data-left" in toks or "comment-data-button" in toks:
            continue
        ident = _cls(c) + " " + (c.attrs.get("id") or "")
        if _JUNK_RE.search(ident):
            t = _text_of(c).strip()
            if len(t) < 300 or _link_text_len(c) / max(len(t), 1) > 0.5:
                continue
        if c.tag == "img":
            srcv = (c.attrs.get("data-src")
                    or c.attrs.get("data-original")
                    or c.attrs.get("src") or "")
            if not srcv or srcv.startswith("data:"):
                continue
            if not re.match(r"https?:", srcv):
                srcv = urljoin(base_url, srcv)
            out.append(f'<img src="{_esc(srcv)}" '
                       f'alt="{_esc(c.attrs.get("alt") or "")}">')
            continue
        if c.tag == "br":
            out.append("<br>")
            continue
        if c.tag == "hr":
            out.append("<hr>")
            continue
        inner = _serialize(c, base_url)
        if c.tag == "a":
            href = c.attrs.get("href") or "#"
            if href.startswith("javascript:"):
                href = "#"
            elif not re.match(r"(https?:|#|mailto:)", href):
                href = urljoin(base_url, href)
            out.append(f'<a href="{_esc(href)}">{inner}</a>')
        elif c.tag in ("div", "p", "span", "section", "article", "ul",
                       "ol", "li", "table", "thead", "tbody", "tr",
                       "td", "th", "blockquote", "pre", "h1", "h2",
                       "h3", "h4", "h5", "h6", "strong", "b", "em",
                       "i", "u", "font", "small", "sub", "sup",
                       "code", "figure", "figcaption", "main", "dl",
                       "dt", "dd"):
            out.append(f"<{c.tag}>{inner}</{c.tag}>")
        else:
            out.append(inner)
    return "".join(out)


def _pick_body(root):
    for n in _walk(root):
        if n.attrs.get("id") == "js_content":
            return n
    for n in _walk(root):
        if "article-text" in _tokens(n):
            return n
    best, best_score = None, 0.0
    for n in _walk(root):
        if n.tag not in ("div", "section", "article", "main", "td"):
            continue
        t = _text_of(n).strip()
        tl = len(t)
        if tl < 200:
            continue
        lr = _link_text_len(n) / tl
        ps = sum(1 for d in _walk(n) if d.tag in ("p", "br", "h2", "h3"))
        ntags = sum(1 for _ in _walk(n))
        score = (tl * (1 - lr) + 60 * ps) * (tl / (tl + 25 * ntags))
        if score > best_score:
            best, best_score = n, score
    if best is not None:
        t = _text_of(best).strip()
        net = len(t) * (1 - _link_text_len(best) / max(len(t), 1))
        if net < 150:
            return None
        long_paras = 0
        for d in _walk(best):
            own = "".join(c for c in d.children
                          if isinstance(c, str)).strip()
            if len(own) >= 60:
                long_paras += 1
        if long_paras < 2:
            return None
    return best


def _render_comment(block, base_url):
    user, when = "", ""
    for d in _walk(block):
        if d.tag == "a" and ("user-name" in _tokens(d)
                             or "/blog/" in (d.attrs.get("href") or "")):
            user = _text_of(d).strip()
            if user:
                break
    m = _TS_RE.search(_text_of(block))
    if m:
        when = m.group(0)
    text_node = None
    for d in _walk(block):
        if "comment-data-text" in _tokens(d):
            text_node = d
            break
    if text_node is not None:
        inner = _serialize(text_node, base_url)
    else:
        inner = _serialize(block, base_url)
    meta = ""
    if user:
        meta += f"<b>{_esc(user)}</b>"
    if when:
        meta += f" · {_esc(when)}"
    return (f'<div class="cmt"><div class="cmt-meta">{meta}</div>'
            f'<div class="cmt-body">{inner}</div></div>')


def _pick_comments(root, body, base_url):
    blocks = [n for n in _walk(root) if "comment-data" in _tokens(n)]
    if len(blocks) >= 2:
        return [_render_comment(b, base_url) for b in blocks]
    body_ids = set()
    node = body
    while node is not None:
        body_ids.add(id(node))
        node = node.parent
    if body is not None:
        for d in _walk(body):
            body_ids.add(id(d))
    best, best_score = None, 0
    for n in _walk(root):
        if id(n) in body_ids:
            continue
        if n.tag not in ("div", "section", "ul", "article"):
            continue
        t = _text_of(n).strip()
        if len(t) < 100:
            continue
        ts = len(_TS_RE.findall(t))
        if ts < 3:
            continue
        ident = (_cls(n) + " " + (n.attrs.get("id") or "")).lower()
        score = ts * 120
        if re.search(r"comment|reply|huifu|pinglun", ident):
            score += 400
        if score > best_score:
            best, best_score = n, score
    if best is not None:
        return [_serialize(best, base_url)]
    return []


# ---- 纪律线作者（晨间复盘专栏）公众号文章纯净化 ------------------------------
# 他每篇文章的开头模板、文末广告、推广图片都是重复的。抓取时：
# ①带强广告标记的短块直接删（任意位置）；
# ②跨文章比对：头部/尾部出现过的相同段落、重复出现的图片删掉
#   （指纹存 grab_boilerplate.json，抓得越多删得越准）；
# ③护栏：正文长段（≥300 字）永不删；总删除超过四成则整体放弃。
_AD_MARKERS = re.compile(
    r"训练营|课程|报名|扫码|二维码|小鹅通|知识星球|限时优惠|优惠价|"
    r"名额有限|添加.{0,4}微信|客服微信|长按.{0,6}(识别|扫码)|"
    r"扫码.{0,6}关注|关注.{0,6}公众号|点(击|个).{0,4}在看|"
    r"原价\d|现价仅|拼团|免费领取|领取资料|付费专栏|订阅专栏")


def _unit_sig(node):
    t = re.sub(r"\s+", "", _text_of(node))
    if len(t) < 8:
        imgs = [d for d in _walk(node) if d.tag == "img"]
        if len(imgs) == 1:
            a = imgs[0].attrs
            srcv = (a.get("data-src") or a.get("data-original")
                    or a.get("src") or "")
            if srcv:
                return "img:" + srcv
        return ""
    return "txt:" + hashlib.md5(t.encode("utf-8")).hexdigest()


def _bp_path():
    return os.path.join(APP_DIR, "grab_boilerplate.json")


def _leaf_blocks(body):
    """正文里的最内层分块（内部不再含块级元素的 p/section 等），
    按文档顺序返回。章节式包装（section 套 section）下，顶层
    分块会把页眉杂质和正文粘成一个巨块，只能下沉到叶子层洗。"""
    blocks = []
    _BLK = ("p", "section", "h1", "h2", "h3", "h4", "blockquote",
             "li")

    def has_block_desc(n):
        return any(d.tag in _BLK for d in _walk(n) if d is not n)

    def rec(n):
        for c in n.children:
            if isinstance(c, str):
                continue
            if c.tag in _BLK and not has_block_desc(c):
                blocks.append(c)
            else:
                rec(c)

    rec(body)
    return blocks


def _clean_wechat_body(body):
    units = _leaf_blocks(body)
    if len(units) < 4:
        return
    store = load_json(_bp_path(), {}) or {}
    head_seen = store.get("head", {})
    tail_seen = store.get("tail", {})
    img_seen = store.get("img", {})
    drop = set()

    def _is_real(u):
        t = re.sub(r"\s+", "", _text_of(u))
        if len(t) < 40 or _AD_MARKERS.search(t):
            return False
        # 免责声明类段落再长也是页眉模板，不算正文
        if any(k in t for k in
               ("不构成", "风险自担", "仅供参考", "据此操作")):
            return False
        return True

    def _offtopic(t):
        return (bool(_TAIL_OFFTOPIC.search(t))
                and not any(w in t for w in _STOCK_WORDS))

    # 正文锚点：长段是锚点；带股市词的中短段也是锚点（他的
    # 正文里短段很多，只认长段会把后半篇正文误划进文末区，
    # 连图表图片一起删掉——2026-11-05 那篇实测踩过）
    def _is_anchor(u):
        t = re.sub(r"\s+", "", _text_of(u))
        if not t or _offtopic(t):
            return False
        if _is_real(u):
            return True
        if (len(t) >= 12 and not _AD_MARKERS.search(t)
                and any(w in t for w in _STOCK_WORDS)
                and not any(k in t for k in
                            ("不构成", "风险自担", "仅供参考",
                             "据此操作"))):
            return True
        return False

    anchor_idx = [i for i, u in enumerate(units) if _is_anchor(u)]
    first_real = anchor_idx[0] if anchor_idx else -1
    last_real = anchor_idx[-1] if anchor_idx else -1
    # 头部区（第一个正文长段之前）：图片与时刻表类短行都是每篇
    # 重复的页眉杂质——重要提示图、复购图（「正文」线印在图里）、
    # 发布时间表，第一篇就清，不等跨篇学习
    if first_real > 0:
        for u in units[:first_real]:
            t = re.sub(r"\s+", "", _text_of(u))
            if _unit_sig(u).startswith("img:"):
                drop.add(id(u))
            elif 0 < len(t) < 40 and (
                    len(t) < 12 or any(
                        k in t for k in
                        ("推送", "公众号", "关注", "提示", "声明",
                         "免责"))):
                drop.add(id(u))
    drop_soft = set()
    for u in units:  # 广告块：任意位置（模糊规则，受安全阀约束）
        t = re.sub(r"\s+", "", _text_of(u))
        if 0 < len(t) < 300:
            hits = len(_AD_MARKERS.findall(t))
            if hits >= 2 or (hits >= 1 and len(t) <= 120):
                drop_soft.add(id(u))
    for i, u in enumerate(units):  # 紧挨广告块的无字图片（二维码等）
        if id(u) in drop or id(u) in drop_soft:
            continue
        if _unit_sig(u).startswith("img:"):
            for j in (i - 1, i + 1):
                if 0 <= j < len(units) and (
                        id(units[j]) in drop
                        or id(units[j]) in drop_soft):
                    drop_soft.add(id(u))
                    break
    if first_real > 0:  # 头部重复段（只在头部区内比对）
        for u in units[:first_real]:
            if id(u) in drop:
                continue
            s = _unit_sig(u)
            if s.startswith("txt:") and s in head_seen:
                drop.add(id(u))
    if 0 <= last_real < len(units) - 1:  # 尾部重复段（只在尾部区内）
        for u in units[last_real + 1:]:
            if id(u) in drop:
                continue
            s = _unit_sig(u)
            if s.startswith("txt:") and s in tail_seen:
                drop.add(id(u))
    # 注意：正文区的图片永不按「见过」删——同一篇文章重抓、
    # 或不同文章复用同一张图，都不该把正文配图删掉
    # 文末广告区：他文末大部分是广告且常换花样——最后一个
    # 正文长段之后，有广告实据时把广告块、图片、短块清掉
    if 0 <= last_real < len(units) - 1:
        zone = units[last_real + 1:]
        # 先要有广告实据（标记词/图片/已知尾巴段），否则尾部
        # 可能只是正文的收尾短句，不动它
        has_ad = any(
            _AD_MARKERS.search(re.sub(r"\s+", "", _text_of(u)))
            or _unit_sig(u).startswith("img:")
            or _unit_sig(u) in tail_seen
            or _offtopic(re.sub(r"\s+", "", _text_of(u)))
            for u in zone)
        if has_ad:
            for u in zone:
                t = re.sub(r"\s+", "", _text_of(u))
                if (len(t) < 40 or _AD_MARKERS.search(t)
                        or _unit_sig(u).startswith("img:")
                        or (t and _offtopic(t))):
                    drop.add(id(u))
    # 记录本次指纹（用删除前的原始分块）：只记头部区与尾部区
    # 的段落——正文段落永不入库，否则重抓同一篇会把正文删掉
    if first_real > 0:
        for u in units[:first_real]:
            s = _unit_sig(u)
            if s.startswith("txt:"):
                head_seen[s] = head_seen.get(s, 0) + 1
    if 0 <= last_real < len(units) - 1:
        for u in units[last_real + 1:]:
            s = _unit_sig(u)
            if s.startswith("txt:"):
                tail_seen[s] = tail_seen.get(s, 0) + 1
    try:
        with open(_bp_path(), "w", encoding="utf-8") as fh:
            json.dump({"head": head_seen, "tail": tail_seen,
                       "img": img_seen}, fh, ensure_ascii=False)
    except Exception:
        pass
    # 安全阀只管模糊规则（广告标记/邻图）：它们要删的文字超
    # 全文一半就整体放弃。头部区/文末区的结构性删除不受此限
    # ——他文末广告真能占到半篇，那是事实不是误删。
    total_t = sum(len(re.sub(r"\s+", "", _text_of(u))) for u in units)
    soft_t = sum(len(re.sub(r"\s+", "", _text_of(u)))
                 for u in units if id(u) in drop_soft)
    if not total_t or soft_t <= 0.5 * total_t:
        drop |= drop_soft
    if not drop:
        return
    for u in units:
        if id(u) in drop and u.parent is not None:
            try:
                u.parent.children.remove(u)
            except ValueError:
                pass


def _extract_meta(html, dom):
    """抓作者与发表时间：微信看公众号名与 ct 时间戳，
    其他站看 meta/time 标签与正文外的博客作者链接。"""
    author, pubtime = "", ""
    m = re.search(r'id="js_name"[^>]*>([^<]+)<', html)
    if m:
        author = m.group(1).strip()
    if not author:
        m = re.search(r'<meta[^>]+name=["\']author["\'][^>]*'
                      r'content=["\']([^"\']+)', html, re.I)
        if m:
            author = m.group(1).strip()
    if not author:
        m = re.search(r'"nickname"\s*:\s*"([^"]+)"', html)
        if m:
            author = m.group(1).strip()
    if not author and dom is not None:
        for n in _walk(dom.root):
            if n.tag != "a":
                continue
            href = n.attrs.get("href") or ""
            if "/blog/" not in href and "user" not in href:
                continue
            node, in_cmt = n, False
            while node is not None:
                if "comment-data" in _tokens(node):
                    in_cmt = True
                    break
                node = node.parent
            if in_cmt:
                continue
            t = _text_of(n).strip()
            if t and len(t) <= 30:
                author = t
                break
    m = re.search(r'\bct\s*=\s*["\'](\d{10})["\']', html)
    if m:
        try:
            pubtime = datetime.fromtimestamp(
                int(m.group(1)), LOCAL_TZ).strftime("%Y-%m-%d %H:%M")
        except Exception:
            pubtime = ""
    if not pubtime:
        m = re.search(r'(\d{4})年(\d{1,2})月(\d{1,2})日\s*'
                      r'(\d{1,2}):(\d{2})', html)
        if m:
            pubtime = (f"{int(m.group(1)):04d}-{int(m.group(2)):02d}-"
                       f"{int(m.group(3)):02d} {int(m.group(4)):02d}:"
                       f"{m.group(5)}")
    if not pubtime:
        m = re.search(r'<meta[^>]+property=["\']article:published_time'
                      r'["\'][^>]*content=["\']([^"\']+)', html, re.I)
        if m:
            pubtime = m.group(1).strip()[:16].replace("T", " ")
    if not pubtime:
        m = re.search(r'<time[^>]+datetime=["\']([^"\']+)', html, re.I)
        if m:
            pubtime = m.group(1).strip()[:16].replace("T", " ")
    return author, pubtime


_DIVIDER_CHARS = re.compile(r"[\s\-—–·・~＝=…_【】\[\]（）()、，,：:。.]+")


def _is_body_marker(node):
    """分块文字剥掉分隔符后恰为「正文」类字样 → 正文分隔线。"""
    t = _DIVIDER_CHARS.sub("", _text_of(node))
    return t in ("正文", "正文开始", "以下正文", "以下是正文")


def _unit_parent(body):
    """找到真正装着段落分块的那一层：公众号文章常有
    section>section 的单链包装，只看顶层会把整篇当成两三个
    巨块、什么清洗都做不了。"""
    node = body
    for _ in range(4):
        kids = [c for c in node.children if not isinstance(c, str)]
        if len(kids) >= 5:
            return node
        nxt, nxt_kids = None, -1
        for k in kids:
            kk = len([c for c in k.children
                      if not isinstance(c, str)])
            if kk > nxt_kids:
                nxt, nxt_kids = k, kk
        if nxt is not None and (nxt_kids >= 5
                                or (nxt_kids >= 1 and len(kids) <= 2)):
            node = nxt
            continue
        return node
    return node


_TAIL_OFFTOPIC = re.compile(
    r"回购|补贴|下单|橱窗|包邮|直发|团购|秒杀|水果|汁水|清甜|多汁|鲜果|橙子|选品|果园|"
    r"口感|血糖|两餐|包甜|新鲜直达")
_STOCK_WORDS = ("股", "涨", "跌", "板", "仓位", "指数", "资金",
                "大盘", "成交", "量能", "黄线", "尾盘")


def _cut_before_body_marker(body):
    """文章顶部常有一段与正文无关的说明/广告，下面有一条
    「—— 正文 ——」分隔线：线以上连同线本身一律切掉。
    只看前 12 个分块，避免误伤正文中间的同名小节。"""
    parent = _unit_parent(body)
    units = [c for c in parent.children if not isinstance(c, str)]
    for i, u in enumerate(units[:12]):
        if _is_body_marker(u):
            kill = {id(x) for x in units[:i + 1]}
            parent.children = [
                c for c in parent.children
                if isinstance(c, str) or id(c) not in kill]
            return
        kids = [c for c in u.children if not isinstance(c, str)]
        for j, k in enumerate(kids):
            if _is_body_marker(k):
                kill = {id(x) for x in units[:i]}
                parent.children = [
                    c for c in parent.children
                    if isinstance(c, str) or id(c) not in kill]
                kk = {id(x) for x in kids[:j + 1]}
                u.children = [
                    c for c in u.children
                    if isinstance(c, str) or id(c) not in kk]
                return
    for i, lf in enumerate(_leaf_blocks(body)[:20]):
        if _is_body_marker(lf):
            for x in _leaf_blocks(body)[:i + 1]:
                if x.parent is not None:
                    try:
                        x.parent.children.remove(x)
                    except ValueError:
                        pass
            return


# ---- 文末带货广告段切除（v87） ----------------------------------
# 带货广告往往在正文讲完之后才开始（话题整体切换成卖货），篇幅
# 还不短：既有清洗按「最后一个正文长段」划文末区，长广告段
# 本身会被当成正文锚点，整段漏过（#063《好时光》文末白沙液
# 带货就是这样漏进存档的）。这里另加一条保守的后缀切除：
# 只切「广告起始段→文末」的连续后缀，中间内容永不动；多信号
# 齐备才下手——起始段推销信号≥2 类、起始段之后不再出现盘面/
# 个股内容、后缀内有 ≥2 个推销段或「推销段+商品图」；信号
# 不足一律保留原文，宁可漏删不误删。切完在文末留一行小字
# 标记，让人知道动过。
_AD_CUT_MARK = "（文末推广内容已移除）"
_AD_CUT_NOTE = ('<p style="color:#8494a7;font-size:13.5px">'
                + _AD_CUT_MARK + "</p>")
_AD_PROMO_CATS = (
    re.compile(r"优惠|补贴|折扣|薅羊毛|大促|秒杀|特价|限时|"
               r"双十一|双12|双十二|省下|省了|省好几|到手价|"
               r"到手是|到手只要|活动价|粉丝福利|领券|优惠券"),
    re.compile(r"\d+(?:\.\d+)?\s*(?:元|块钱|块)|￥\s*\d|"
               r"只要[^。]{0,8}\d"),
    re.compile(r"\d+\s*(?:ml|ML|毫升|瓶|度|克|斤|盒|罐|件|套)|"
               r"口粮酒|兼香|浓香型|酱香型|礼盒|整箱"),
    re.compile(r"下单|购买|橱窗|小店|扫码|二维码|团购|"
               r"点击.{0,4}(?:购买|下单)|链接在.{0,4}(?:下面|文末)"),
    re.compile(r"组合|套装"),
)
_AD_MARKET_WORDS = _STOCK_WORDS + (
    "涨停", "跌停", "板块", "题材", "龙头", "反弹", "突破",
    "回踩", "日线", "周线", "月线", "竞价", "开盘", "收盘",
    "个股", "短线", "做T", "机器人", "物理AI")
_AD_TRANSITION = re.compile(
    r"^(?:顺便|插一句|插播|说个事|说一句|最后说|另外说|推荐一下|安利)")


def _promo_cats(t):
    """命中的推销信号类别数（促销/价格/规格/购买动作/打包）。"""
    return sum(1 for rx in _AD_PROMO_CATS if rx.search(t))


def _is_market_block(t):
    return len(t) >= 12 and any(w in t for w in _AD_MARKET_WORDS)


def _strip_ad_suffix_units(container):
    """在 DOM 容器内切除文末广告后缀，返回是否切了。
    container 可为正文 body 节点或包着 frag 的解析根。"""
    units = _leaf_blocks(container)
    if len(units) < 4:
        return False
    texts = [re.sub(r"\s+", "", _text_of(u)) for u in units]
    total_t = sum(len(t) for t in texts)
    if total_t < 200:
        return False
    # 最后一个盘面/正文内容块，其后才是可切区（长段计正文须
    # 零推销信号：带弱推销信号的长段可能是广告引子，不能当锚点）
    last_content = -1
    for i, t in enumerate(texts):
        if _is_market_block(t) or (len(t) >= 60
                                   and _promo_cats(t) == 0):
            last_content = i
    if last_content < 0 or last_content >= len(units) - 1:
        return False
    start = None
    for i in range(last_content + 1, len(units)):
        if _promo_cats(texts[i]) >= 2:
            start = i
            break
    if start is None:
        return False
    # 起始段之后不许再出现盘面/正文内容（话题必须整体切走）
    for j in range(start + 1, len(units)):
        if _is_market_block(texts[j]) or (
                len(texts[j]) >= 60 and _promo_cats(texts[j]) == 0):
            return False
    suffix = list(range(start, len(units)))
    n_promo = sum(1 for i in suffix if _promo_cats(texts[i]) >= 1)
    n_img = sum(1 for i in suffix
                if any(d.tag == "img" for d in _walk(units[i])))
    if n_promo < 2 and not (n_promo >= 1 and n_img >= 1):
        return False
    if sum(len(texts[i]) for i in suffix) > 0.65 * total_t:
        return False
    # 起始段前紧挨着的弱信号段/短过渡句一并切（还在可切区内、
    # 且不是正文内容块），免得留半句广告引子或没头的话吊在文末
    while start - 1 > last_content:
        pt = texts[start - 1]
        if _is_market_block(pt):
            break
        if ((_promo_cats(pt) >= 1 and len(pt) <= 120)
                or (len(pt) <= 24 and _AD_TRANSITION.search(pt))):
            start -= 1
        else:
            break
    for i in range(start, len(units)):
        u = units[i]
        if u.parent is not None:
            try:
                u.parent.children.remove(u)
            except ValueError:
                pass
    return True


def _strip_ad_suffix_frag(frag):
    """已序列化 frag → (新 frag, 是否有改动)。评论区段先摘开
    只洗正文；既有标记先摘再判、按结果决定去留，重复跑不叠加。"""
    orig = frag
    had_mark = _AD_CUT_MARK in frag
    if had_mark:
        frag = re.sub(r"<p[^>]*>\s*（文末推广内容已移除）\s*</p>",
                      "", frag)
    head, tail = frag, ""
    ci = frag.find('<h2 class="cmth">')
    if ci >= 0:
        head, tail = frag[:ci], frag[ci:]
    dom = _Dom()
    try:
        dom.feed(head)
    except Exception:
        return orig, False
    cut = False
    try:
        cut = _strip_ad_suffix_units(dom.root)
    except Exception:
        cut = False
    if cut:
        head = _serialize(dom.root, "")
    if cut or had_mark:
        head += _AD_CUT_NOTE
    new = head + tail
    return new, new != orig


_ART_ADFIX_DONE = [False]


def _articles_adstrip_once():
    """存量抓文章回填（每进程一次，比照星球标题回填）：清单里
    id 以 article- 开头的条目，读存盘页正文跑同一套后缀切除，
    有改动才写回原文件；幂等，多次打开结果不变。"""
    if _ART_ADFIX_DONE[0]:
        return
    _ART_ADFIX_DONE[0] = True
    try:
        with LOCK:
            for e in load_manifest():
                if not str(e.get("id") or "").startswith("article-"):
                    continue
                rel = e.get("full") or e.get("body") or ""
                if not rel:
                    continue
                path = os.path.join(reports_root(), rel)
                try:
                    with open(path, encoding="utf-8") as fh:
                        doc = fh.read()
                except Exception:
                    continue
                m = re.search(
                    r'(<div class="article">)(.*)'
                    r'(</div>\s*</div>\s*</body>)', doc, re.S)
                if not m:
                    continue
                newfrag, changed = _strip_ad_suffix_frag(m.group(2))
                if changed:
                    doc = (doc[:m.start(2)] + newfrag
                           + doc[m.end(2):])
                    try:
                        with open(path, "w", encoding="utf-8") as fh:
                            fh.write(doc)
                        log("存量文章文末推广已切除：" + rel)
                    except Exception:
                        pass
    except Exception:
        pass


def _extract_article(html, base_url):
    title = ""
    m = re.search(r'<meta[^>]+property=["\']og:title["\'][^>]*'
                  r'content=["\']([^"\']+)', html, re.I)
    if not m:
        m = re.search(r"<title[^>]*>(.*?)</title>", html, re.S | re.I)
    if m:
        title = re.sub(r"<[^>]+>", "", m.group(1)).strip()
    dom = _Dom()
    try:
        dom.feed(html)
    except Exception:
        pass
    body = _pick_body(dom.root)
    if body is None:
        return title, "", "", "", ""
    try:
        _cut_before_body_marker(body)
    except Exception:
        pass
    if "mp.weixin.qq.com" in base_url and "晨间复盘专栏" in html:
        try:
            _clean_wechat_body(body)
        except Exception:
            pass
    ad_cut = False
    try:
        ad_cut = _strip_ad_suffix_units(body)
    except Exception:
        ad_cut = False
    frag = _serialize(body, base_url)
    if ad_cut:
        frag += _AD_CUT_NOTE
    cmts = _pick_comments(dom.root, body, base_url)
    if cmts:
        frag += ('<h2 class="cmth">💬 评论区</h2>' + "".join(cmts))
    text = re.sub(r"<[^>]+>", "", frag)
    author, pubtime = _extract_meta(html, dom)
    return title, frag, text, author, pubtime


def _article_page(title, frag, url, author="", pubtime=""):
    t = _esc(title)
    return f"""<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{t}</title><style>
body {{ margin:0; background:#eef1f5; color:#1c2733;
  font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif; }}
.wrap {{ max-width:860px; margin:0 auto; padding:26px 22px 60px;
  background:#fff; min-height:100vh;
  box-shadow:0 2px 18px rgba(31,58,95,.08); }}
h1.at {{ font-size:24px; line-height:1.4; margin:2px 0 8px; }}
.src {{ color:#7a8794; font-size:13px; margin-bottom:18px;
  border-bottom:1px solid #e5e9ee; padding-bottom:12px;
  word-break:break-all; }}
.src a {{ color:#2563eb; }}
.article {{ font-size:16.5px; line-height:1.85; word-break:break-word; }}
.article img {{ max-width:100%; height:auto; }}
.article table {{ border-collapse:collapse; max-width:100%; }}
.article td, .article th {{ border:1px solid #dfe4ea; padding:5px 8px; }}
.article a {{ color:#2563eb; }}
.article h1 {{ font-size:21px; }} .article h2 {{ font-size:19px; }}
.article h3 {{ font-size:17px; }}
.cmth {{ font-size:19px; margin:34px 0 6px; padding-top:18px;
  border-top:2px solid #e5e9ee; }}
.cmt {{ padding:12px 0; border-bottom:1px solid #eef1f5; }}
.cmt-meta {{ color:#7a8794; font-size:13.5px; margin-bottom:4px; }}
.cmt-meta b {{ color:#33475c; }}
.cmt-body {{ font-size:15.5px; line-height:1.75; }}
</style></head><body><div class="wrap">
<h1 class="at">{t}</h1>
<div class="src">{_esc(" · ".join(
    [x for x in [("作者：" + author) if author else "",
                 ("发表：" + pubtime) if pubtime else ""] if x]))}
{" · " if (author or pubtime) else ""}来源：<a href="{_esc(url)}">{_esc(url)}</a> · 本地抓取存档</div>
<div class="article">{frag}</div>
</div></body></html>"""


def grab_article(url_override=None):
    clip = url_override if url_override else _clipboard_text()
    m = re.search(r"https?://[^\s\"'<>]+", clip or "")
    if not m:
        return {"ok": False,
                "msg": "没有链接——手机上把链接粘贴到输入框再抓；电脑上先复制链接再点「抓文章」"}
    url = m.group(0).rstrip(")\uFF09\u3011]\"'")
    try:
        req = urllib.request.Request(url, headers={
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
                          "AppleWebKit/605.1.15 (KHTML, like Gecko) "
                          "Version/14.1.2 Safari/605.1.15",
            "Accept": "text/html,application/xhtml+xml"})
        with _open_direct(req, timeout=25) as resp:
            raw = resp.read()
            charset = resp.headers.get_content_charset() or "utf-8"
            final_url = resp.geturl()
    except Exception as e:
        return {"ok": False, "msg": f"打开链接失败：{e}"}
    try:
        html = raw.decode(charset, errors="replace")
    except (LookupError, UnicodeDecodeError):
        html = raw.decode("utf-8", errors="replace")
    if "tgb.cn/bbs/" in final_url and "article-text" not in html:
        return {"ok": False,
                "msg": "这个淘股吧链接是列表版式，抓不到正文——打开文章本体后再复制链接试试"}
    title, frag, text, author, pubtime = _extract_article(
        html, final_url)
    if len(text.strip()) < 200:
        return {"ok": False,
                "msg": "没抓到正文——这个来源可能不让抓（要登录或有验证），换个链接试试"}
    title = (title or "未命名文章")[:80]
    now = datetime.now(LOCAL_TZ)
    date_s, time_s = f"{now:%Y-%m-%d}", f"{now:%H:%M}"
    day_dir = os.path.join(reports_root(), date_s)
    os.makedirs(day_dir, exist_ok=True)
    stem = f"{time_s.replace(':', '')}_{sanitize(title)}"
    rel = f"{date_s}/{stem}.html"
    full_path = os.path.join(reports_root(), rel)
    n = 1
    while os.path.exists(full_path):
        n += 1
        rel = f"{date_s}/{stem}-{n}.html"
        full_path = os.path.join(reports_root(), rel)
    if n > 1:
        stem = f"{stem}-{n}"
    frag = _localize_images(frag, final_url, date_s, stem)
    page = _article_page(title, frag, url, author, pubtime)
    with open(full_path, "w", encoding="utf-8") as fh:
        fh.write(page)
    entry = {"id": f"article-{date_s}-{time_s}-{title}", "date": date_s,
             "time": time_s, "subject": title, "full": rel, "body": rel,
             "read": False, "author": author, "pubtime": pubtime,
             "url": url}
    if author and "晨间复盘专栏" in author:
        entry["fav"] = "纪律"
    with LOCK:
        mlist = load_manifest()
        mlist.append(entry)
        save_manifest(mlist)
    discipline_push_kick()
    return {"ok": True, "title": title}


# ---- v101：纪律线文章邮件推送 ------------------------------------
# 归入「纪律」分类的文章（作者＝晨间复盘专栏）在抓取保存后自动把落盘
# HTML 全文作附件、用本机 163 凭据经 SMTP 推给 Muse 侧入库；服务
# 启动时与每次新抓取后补扫未推送/失败的（含存量全量回填，按发表
# 时间升序）。状态存 reports 根目录 discipline_push_state.json（键＝来源
# URL）；同一篇一小时内最多试一次；全程异常只记日志、不影响主服务。
DISCIPLINE_PUSH_TO = ""  # 在 config.json 的 discipline_push_to 里填
_YZ_LOCK = threading.Lock()
_YZ_STATE_CACHE = {"mtime": None, "data": {}}


def discipline_push_state_path():
    return os.path.join(reports_root(), "discipline_push_state.json")


def _discipline_push_enabled():
    return bool(CFG.get("discipline_push_enabled", True))


def _discipline_push_to():
    return CFG.get("discipline_push_to") or DISCIPLINE_PUSH_TO


def _discipline_load_state():
    return load_json(discipline_push_state_path(), {})


def _discipline_state_cached():
    """UI 渲染用：按文件 mtime 缓存推送状态，避免逐行读盘。"""
    p = discipline_push_state_path()
    try:
        mt = os.stat(p).st_mtime_ns
    except OSError:
        mt = None
    if _YZ_STATE_CACHE["mtime"] != mt:
        _YZ_STATE_CACHE["data"] = load_json(p, {})
        _YZ_STATE_CACHE["mtime"] = mt
    return _YZ_STATE_CACHE["data"]


def _discipline_entry_url(e):
    """条目来源 URL：新抓条目读 url 字段；存量条目从落盘页 .src 行反解。"""
    u = (e.get("url") or "").strip()
    if u:
        return u
    rel = e.get("full") or e.get("body") or ""
    if not rel:
        return ""
    try:
        with open(os.path.join(reports_root(), rel), encoding="utf-8",
                  errors="replace") as fh:
            head = fh.read(20000)
        m = re.search(r"来源：<a href=\"([^\"]+)\"", head)
        if m:
            return m.group(1).replace("&amp;", "&")
    except OSError:
        pass
    return ""


def _discipline_build_message(e, url):
    """组装一封推送邮件，返回 (EmailMessage, 附件一文件名)。"""
    title = e.get("subject") or "未命名文章"
    pubdate = (e.get("pubtime") or e.get("date") or "")[:10]
    with open(os.path.join(reports_root(), e["full"]), "rb") as fh:
        html_bytes = fh.read()
    digest = hashlib.md5(url.encode("utf-8")).hexdigest()[:8]
    fname = f"discipline-{pubdate}-{digest}.html"
    msg = EmailMessage()
    msg["From"] = CFG.get("email", "")
    msg["To"] = _discipline_push_to()
    msg["Subject"] = f"【纪律线推送】{pubdate} {title}"
    msg.set_content("纪律线文章自动推送，全文见附件。")
    msg.add_attachment(html_bytes, maintype="text", subtype="html",
                       filename=fname)
    meta = (f"来源URL: {url}\n"
            f"发表时间: {e.get('pubtime') or ''}\n"
            f"抓取时间: {e.get('date', '')} {e.get('time', '')}\n"
            f"标题: {title}\n")
    msg.add_attachment(meta.encode("utf-8"), maintype="text",
                       subtype="plain", filename="meta.txt")
    return msg, fname


def _discipline_deliver(msg, fname):
    """发送一封：DRY 模式只把组装好的 .eml 落盘捕获，不连网；
    否则走 163 SMTP_SSL（凭据复用 config 的 email/auth_code）。"""
    if os.environ.get("DISCIPLINE_PUSH_SMTP_DRY") == "1":
        d = os.environ.get("DISCIPLINE_PUSH_DRY_DIR") or os.path.join(
            reports_root(), "discipline_push_dry")
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, fname[:-5] + ".eml"), "wb") as fh:
            fh.write(msg.as_bytes())
        return
    with smtplib.SMTP_SSL("smtp.163.com", 465, timeout=30) as srv:
        srv.login(CFG.get("email", ""), CFG.get("auth_code", ""))
        srv.send_message(msg)


def _discipline_push_scan():
    """扫一遍纪律分类文章：未推送、且距上次尝试已满一小时的逐篇推
    （按发表时间升序，老的先发）；SMTP 成功才记 sent。全程吞异常。"""
    if not _YZ_LOCK.acquire(blocking=False):
        return
    try:
        if not _discipline_push_enabled():
            return
        with LOCK:
            manifest = load_manifest()
        items = []
        for e in manifest:
            if e.get("fav") == "纪律" and e.get("full"):
                u = _discipline_entry_url(e)
                if u:
                    items.append((e.get("pubtime") or "", e, u))
        items.sort(key=lambda x: x[0])
        state = _discipline_load_state()
        now = time.time()
        for _pub, e, url in items:
            st = state.get(url) or {}
            if st.get("status") == "sent":
                continue
            if now - float(st.get("try_ts") or 0) < 3600:
                continue
            try:
                msg, fname = _discipline_build_message(e, url)
                _discipline_deliver(msg, fname)
                state[url] = {
                    "status": "sent",
                    "at": f"{datetime.now():%Y-%m-%d %H:%M:%S}",
                    "try_ts": now}
                log(f"纪律线推送已发送：{e.get('subject', '')}")
            except Exception as ex:
                state[url] = {
                    "status": "failed",
                    "at": f"{datetime.now():%Y-%m-%d %H:%M:%S}",
                    "try_ts": now}
                log(f"纪律线推送失败：{e.get('subject', '')}：{ex}")
            save_json(discipline_push_state_path(), state)
    except Exception as ex:
        log(f"纪律线推送扫描异常：{ex}")
    finally:
        _YZ_LOCK.release()


def discipline_push_kick():
    """后台线程触发一次推送扫描（服务启动时＋每次新抓取后调用）。"""
    try:
        threading.Thread(target=_discipline_push_scan, daemon=True).start()
    except Exception:
        pass


def _discipline_status_text(e):
    """UI 小字状态：已推送 MM-DD HH:MM／待推送／推送失败。"""
    if e.get("fav") != "纪律":
        return ""
    st = _discipline_state_cached().get(_discipline_entry_url(e)) or {}
    if st.get("status") == "sent":
        return "已推送 " + (st.get("at") or "")[5:16]
    if st.get("status") == "failed":
        return "推送失败"
    return "待推送"


def _header_info(raw_header):
    """从邮件头字节里取发件人、Message-ID、日期、主题。"""
    msg = email.message_from_bytes(raw_header, policy=email.policy.default)
    frm = str(msg["From"] or "")
    mid = (msg["Message-ID"] or "").strip()
    subj = str(msg["Subject"] or "")
    dt = None
    try:
        dt = msg["Date"].datetime if msg["Date"] else None
    except Exception:
        dt = None
    return frm, mid, dt, subj


def fetch_once(limit=0, cap=0, manual=False):
    """不用服务器端 FROM 搜索（163 的 IMAP 按发件人搜索实测搜不到）：
    拉最近 400 封的邮件头、在本地按发件人＋日期过滤，再逐封拉正文。
    manual=True（手动点「获取邮件」）时：清单里已不存在的邮件
    （被删过的）重新纳入处理——删掉再拉能连附件一起找回；
    自动拉取不走这条，删掉的不会自己回来。"""
    state = load_json(STATE_PATH, {"done": []})
    done = set(state.get("done", []))
    if manual:
        try:
            have = {e.get("id") for e in load_manifest()}
            done = {m for m in done if m in have}
        except Exception:
            pass
    # 连接带 30 秒超时：网络僵住时这一趟自动断开、下趟重来，
    # 不让一次卡住的连接把后续自动拉取全堵死（老 Python 无此参数时降级）
    try:
        conn = imaplib.IMAP4_SSL(CFG.get("imap_host", "imap.163.com"),
                                 int(CFG.get("imap_port", 993)), timeout=30)
    except TypeError:
        conn = imaplib.IMAP4_SSL(CFG.get("imap_host", "imap.163.com"),
                                 int(CFG.get("imap_port", 993)))
    new_entries = []
    try:
        conn.login(CFG["email"], CFG["auth_code"])
        send_imap_id(conn)
        conn.select("INBOX", readonly=True)
        _typ, data = conn.uid("search", None, "ALL")
        uids = data[0].split() if data and data[0] else []
        uids = uids[-400:]
        if limit:
            uids = uids[-limit:]
        cutoff = datetime.now().astimezone() - timedelta(
            days=int(CFG.get("lookback_days", 4)) + 1)
        broken = set()
        try:
            broken = {e.get("id") for e in load_manifest()
                      if e.get("body") and not e.get("full")
                      and e.get("id")}
        except Exception:
            broken = set()
        targets = []
        recover = set()
        have_ids = set()
        try:
            have_ids = {e.get("id") for e in load_manifest()
                        if e.get("id")}
        except Exception:
            have_ids = set()
        sub_seen = set(state.get("sub_recheck", []))
        for i in range(0, len(uids), 100):
            seq = b",".join(uids[i:i + 100]).decode()
            _typ, hdata = conn.uid(
                "fetch", seq,
                "(BODY.PEEK[HEADER.FIELDS (FROM DATE MESSAGE-ID SUBJECT)])")
            for item in hdata or []:
                if not isinstance(item, tuple):
                    continue
                frm, mid, dt, subj = _header_info(item[1])
                if not mid:
                    continue
                if mid in done and mid not in broken:
                    # v86 订阅邮件一次性复查：旧版只认 HTML，订阅邮件
                    # （纯文本＋.txt 附件）被挡下时 mid 已无条件记进
                    # done、从此永久跳过。复查条件＝不在清单里（从未
                    # 入列）＋主题命中订阅特征＋没被 v86 处理过；凡被
                    # v86 处理过的订阅邮件 mid 都记进 sub_recheck，
                    # 用户日后删掉也不会被自动复活（与既有删除口径
                    # 一致，手动拉取仍可找回）。
                    if mid in have_ids or mid in sub_seen:
                        continue
                    if not _SUB_MAIL_RE.match(subj or ""):
                        continue
                    recover.add(mid)
                if CFG["from_addr"].lower() not in frm.lower():
                    continue
                if dt is not None and dt < cutoff:
                    continue
                m = re.search(rb"UID (\d+)", item[0])
                if m:
                    targets.append(m.group(1))
        if cap and len(targets) > cap:
            targets = targets[-cap:]
        for uid in targets:
            _typ, msg_data = conn.uid("fetch", uid, "(RFC822)")
            if not msg_data or not msg_data[0]:
                continue
            msg = email.message_from_bytes(msg_data[0][1],
                                           policy=email.policy.default)
            mid = (msg["Message-ID"] or "").strip()
            with LOCK:
                entry = process_message(msg, done - broken - recover)
                if mid:
                    done.add(mid)
                    if _SUB_MAIL_RE.match(str(msg["Subject"] or "")):
                        sub_seen.add(mid)
                if entry and entry.get("full") and mid in broken:
                    # 回炉修复：给已存的纯正文条目补上完整版，不新增条目
                    m2 = load_manifest()
                    for e2 in m2:
                        if e2.get("id") == mid and not e2.get("full"):
                            e2["full"] = entry["full"]
                            break
                    save_manifest(m2)
                    log(f"已修复缺附件条目：{entry['subject']}")
                    entry = None
                if entry and not (mid in broken
                                  and not entry.get("full")):
                    m2 = load_manifest()
                    m2.append(entry)
                    save_manifest(m2)
                    new_entries.append(entry)
        state["done"] = sorted(done)
        state["sub_recheck"] = sorted(sub_seen)
        save_json(STATE_PATH, state)
        log(f"拉取完成：收件箱近 {len(uids)} 封，匹配 {len(targets)} 封，"
            f"新增 {len(new_entries)} 封")
    finally:
        try:
            conn.logout()
        except Exception:
            pass
    return new_entries


SETTINGS_PATH = os.path.join(APP_DIR, "settings.json")
_DEF_SETTINGS = {"mail_auto": True, "mail_interval_sec": 300,
                 "kpl_auto": True, "kpl_interval_sec": 300, "news_auto": True, "news_interval_sec": 120, "kpl_enabled": True, "news_enabled": True, "zt_enabled": True, "zt_auto": False, "zt_interval_sec": 300, "top_enabled": True, "top_auto": False, "top_interval_sec": 120, "kpl_fast_on": True, "kpl_fast_sec": 10, "zsxq_enabled": True, "zsxq_token": "", "zsxq_interval_min": 30, "hot_enabled": True, "xq_token": "", "art_enabled": True, "tgb_token": "", "jy_token": "", "art_interval_min": 30, "tunnel_enabled_mod": True, "nodes_enabled": True, "health_enabled": True, "browser_enabled": True, "m1_enabled": True, "update_enabled": True}


def _load_settings():
    s = dict(_DEF_SETTINGS)
    try:
        with open(SETTINGS_PATH, encoding="utf-8") as fh:
            got = json.load(fh)
        if isinstance(got, dict):
            s.update({k: got[k] for k in _DEF_SETTINGS if k in got})
    except Exception:
        pass
    return s


def _save_settings(s):
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        with open(SETTINGS_PATH, "w", encoding="utf-8") as fh:
            json.dump(s, fh, ensure_ascii=False)
    except Exception as exc:
        log(f"保存设置失败：{exc}")


def _sleep_interval(base):
    """竞价关键窗口加密拉取：周一至周五 09:27–09:45 每 30 秒一次，
    其余时间用配置间隔（默认 300 秒）。周六、周日放缓到至少
    30 分钟一次（2026-11-08 用户先取消放缓、同日又改回，以此为准）。
    Mac 侧只有星期概念，节假日落到工作日会白跑几趟，无害。"""
    now = datetime.now()
    if now.weekday() >= 5:
        return max(base, 1800)
    if now.weekday() < 5:
        secs = now.hour * 3600 + now.minute * 60 + now.second
        if 9 * 3600 + 27 * 60 <= secs <= 9 * 3600 + 45 * 60 + 59:
            return 30
    return base


def fetcher_loop():
    auth_fails = 0      # 连续登录失败次数
    auth_alerted = False  # 本轮失败是否已经报过警（防重复弹）
    while True:
        s = _load_settings()
        if not s.get("mail_auto", True):
            time.sleep(15)
            continue
        try:
            new = fetch_once(cap=5)
            auth_fails = 0
            auth_alerted = False
            if new:
                log(f"新增 {len(new)} 封：{[e['subject'] for e in new]}")
                for e in new:
                    notify("Muse 选股报告 · 新报告", e["subject"],
                           url=_report_view_url(e))
        except imaplib.IMAP4.error as exc:
            auth_fails += 1
            log(f"IMAP 登录失败：{exc}（授权码不对或 IMAP 未开启）")
            if auth_fails >= 3 and not auth_alerted:
                auth_alerted = True
                log("已连续 3 次登录失败，弹出授权码报警")
                notify("⚠️ 报告服务提醒",
                       "163 邮箱连续 3 次登录失败，报告已暂停下载——"
                       "多半是 IMAP 授权码失效，请检查邮箱设置或更新授权码。",
                       url="/settings")
        except Exception as exc:
            log(f"抓取出错：{type(exc).__name__}: {exc}")
        # 分段睡：开关/频率改动 10 秒内生效
        total = _sleep_interval(int(s.get("mail_interval_sec", 300) or 300))
        slept = 0
        while slept < total:
            step = min(10, total - slept)
            time.sleep(step)
            slept += step
            s2 = _load_settings()
            if not s2.get("mail_auto", True):
                break
            total = _sleep_interval(
                int(s2.get("mail_interval_sec", 300) or 300))





# ---------------- 网页 ----------------

def _esc(s):
    return (s.replace("&", "&amp;").replace("<", "&lt;")
             .replace(">", "&gt;").replace('"', "&quot;"))


_CATS = [
    ("竞价", ("集中竞价", "竞价超预期", "竞价方向", "竞价放量")),
    ("盘中滚动", ("盘中滚动", "盘中方向")),
    ("买点·黄线", ("买点型选股", "黄线回收")),
    ("八份", ("四线八份", "八份")),
    ("尾盘", ("尾盘选股",)),
    ("筛选器", ("筛选",)),
    ("回测记账", ("回测", "记账", "堆量池")),
    ("消息汇总", ("消息汇总", "全球与盘前")),
    ("纪律线文章", ("三分钟",)),
    ("逻辑线", ("逻辑线",)),
]


def _cat_of(subject, fav=None):
    """v104 侧边栏分类（2026-12-15 用户定）：按主题关键词归类；
    纪律线文章另认 fav=纪律（早盘篇主题未必带「三分钟」）。"""
    if fav == "纪律":
        return "纪律线文章"
    if "逻辑线" in subject and "汇总" in subject:
        return "消息汇总"
    for cat, keys in _CATS:
        if any(k in subject for k in keys):
            return cat
    return "其他"


def _sidebar_html(entries):
    counts = {}
    for e in entries:
        c = _cat_of(e["subject"], e.get("fav"))
        counts[c] = counts.get(c, 0) + 1
    items = [f'<div class="sideitem active" data-cat="全部" '
             f'onclick="filterCat(this)">📂 全部'
             f'<span class="sidecnt">{len(entries) - counts.get("买点·黄线", 0)}</span></div>']
    for cat, _keys in _CATS + [("其他", ())]:
        if counts.get(cat):
            items.append(
                f'<div class="sideitem" data-cat="{cat}" '
                f'onclick="filterCat(this)">📁 {cat}'
                f'<span class="sidecnt">{counts[cat]}</span></div>')
    return '<div class="side">' + "".join(items) + "</div>"


def _row_html(e, alt=False):
    main = e.get("full") or e.get("body")
    fname = main.rsplit("/", 1)[-1] if main else ""
    acts = []
    if main:
        acts.append(
            f'<a class="btn newtab tabopen" style="display:none" '
            f'href="javascript:void(0)" '
            f'onclick="event.stopPropagation();'
            f'openInBrowser(\'{main}\', this)">在新标签打开</a>')
    if e.get("full") and e.get("body"):
        acts.append(
            f'<a class="btn bodybtn" href="javascript:void(0)" '
            f'onclick="event.stopPropagation();'
            f'openReport(\'{e["body"]}\')">正文</a>')
    elif main:
        acts.append('<span class="slotph"></span>')
    if main:
        acts.append(
            f'<a class="btn src" href="javascript:void(0)" '
            f'onclick="event.stopPropagation();'
            f'reveal(\'{main}\',\'{fname}\')">源文件</a>')
    if main:
        qmain = quote(main, safe="")
        fav_label = f"⭐ {_esc(e['fav'])}" if e.get("fav") else "☆ 收藏"
        acts.append(
            f'<a class="btn favbtn" href="javascript:void(0)" '
            f'onclick="event.stopPropagation();'
            f'goNav(\'/fav?f={qmain}\')">{fav_label}</a>')
        acts.append(
            f'<a class="btn delbtn" href="javascript:void(0)" '
            f'onclick="event.stopPropagation();'
            f'delReport(\'{qmain}\', this)">删除</a>')
    cls = "row alt" if alt else "row"
    row = (f'<div class="{cls}" data-cat="{_cat_of(e["subject"], e.get("fav"))}" '
           f'onclick="openReport(\'{main}\')">'
           f'<span class="time">{e["time"]}</span>'
           f'<span class="subj">{_esc(e["subject"])}</span>'
           f'<span class="acts">{"".join(acts)}</span></div>')
    if e.get("fav") == "纪律":
        row += ('<div class="rowsub" style="margin:-2px 12px 6px 76px;font-size:12px;'
                'color:#7a8794">📮 纪律线推送：'
                f'{_esc(_discipline_status_text(e))}</div>')
    return row


_PAGE_CSS = """
* { box-sizing: border-box; }
body { font-family:'PingFang SC','Microsoft YaHei',sans-serif;
       background:#e8edf3; margin:0; padding:20px 12px; color:#222; }
.card { background:#fff; border-radius:14px; max-width:min(1550px,98vw); margin:0 auto;
        box-shadow:0 2px 10px rgba(31,58,95,.08); overflow:hidden; }
.head { background:#1f3a5f; color:#fff;
        padding:16px 22px; display:flex; align-items:center; }
.head .ttl { font-size:21px; font-weight:bold; }
.head .r { text-align:right; font-size:13px; white-space:nowrap;
           opacity:.85; }
.note { margin:12px 22px 2px; padding:5px 6px; display:flex; align-items:center; gap:2px; flex-wrap:wrap; background:#eef2f8; border:1px solid #dbe4f0; border-radius:12px; }
.notehint { color:#7a8699; font-size:13px; margin-left:4px; }
.datebar { display:flex; align-items:center; margin:10px 22px 4px; }
.ordbtn { margin-left:10px; border:1px solid #c9d6ea; background:#fff;
  color:#1f3a5f; border-radius:12px; padding:2px 10px; font-size:12.5px;
  cursor:pointer; }
.ordbtn:hover { background:#eaf1fb; }
.datebar .d { font-size:14.5px; font-weight:bold; color:#1f3a5f; }
.datebar .cnt { margin-left:10px; background:#eaf1fb; color:#1f3a5f;
                font-size:12px; border-radius:20px; padding:2px 10px; }
.datebar .line { flex:1; height:2px; background:#dbe4f0; margin-left:14px; }
.rows { padding:6px 12px 10px; }
.layout { display:flex; align-items:stretch; background:#e8edf3; }
.side { width:196px; flex:none; padding:16px 12px; position:sticky; top:0;
  background:#22344d; align-self:stretch; border-radius:0 0 0 14px; }
.side .sideitem { color:#c7d5e8; }
.side .sideitem:hover { background:#2e4565; }
.side .sideitem.active { background:#f0f5fc; color:#1f3a5f; }
.sideitem { display:flex; align-items:center; padding:8px 12px;
  border-radius:9px; cursor:pointer; font-size:14px; font-weight:600;
  color:#33475f; margin-bottom:2px; }
.sideitem:hover { background:#eef4fb; }
.sideitem.active { background:#1f3a5f; color:#fff; }
.sidecnt { margin-left:auto; font-size:12px; opacity:.75; }
.maincol { flex:1; min-width:0; background:#fff; margin:12px 12px 12px 0;
  border-radius:12px; box-shadow:0 2px 10px rgba(31,58,95,.10);
  padding:4px 6px 8px; }
@media (max-width:760px) { .side { display:none; } }
.row { display:flex; align-items:center; gap:10px; padding:7px 12px;
       border-radius:9px; border-left:4px solid transparent; cursor:pointer; }
.row { content-visibility:auto; contain-intrinsic-size:auto 44px; }
.row.alt { background:#f6f9fc; }
.row:hover { background:#fff3df; border-left-color:#e67e22; }
.time { background:#eaf1fb; color:#1f3a5f; font-weight:bold; font-size:12.5px;
        border-radius:6px; padding:2px 7px; min-width:46px; text-align:center; }
.subj { font-size:14px; font-weight:600; }
.xarrow { display:inline-block; color:#8aa0b8; font-size:11px;
          margin-right:5px; transition:transform .15s; }
.row.open .xarrow, .zrow.open .xarrow { transform:rotate(90deg); }
.xpanel { margin:2px 12px 10px 64px; border:1px solid #bfcfe0;
          border-radius:9px; overflow:hidden; background:#dfe8f2;
          padding:8px; }
.xframe { width:100%; height:200px; border:0; display:block;
          background:#fff; border-radius:5px; }
.acts { margin-left:auto; display:flex; gap:6px; align-items:center; flex:none;
  flex-wrap:nowrap; }
.acts .btn { text-align:center; padding-left:0; padding-right:0;
  overflow:hidden; text-overflow:ellipsis; }
.btn.favbtn { min-width:64px; }
.btn.delbtn { min-width:48px; }
.btn { box-sizing:border-box; font-size:12px; color:#1f3a5f; background:#eef4fb;
       border:1px solid #cfdff2; border-radius:20px; padding:4px 12px;
       text-decoration:none; white-space:nowrap;
       box-shadow:0 1px 4px rgba(31,58,95,.12); }
.btn.tabopen { background:#1f3a5f; color:#fff; font-weight:bold;
               border-color:#1f3a5f; width:118px; text-align:center;
               padding-left:0; padding-right:0; }
.btn.bodybtn { background:#fff; border-color:#b9cee8; width:52px;
               text-align:center; padding-left:0; padding-right:0; }
.btn.src { width:68px; text-align:center; padding-left:0;
           padding-right:0; }
.slotph { width:52px; flex:none; }
.btn.src { background:#fdf0e2; border-color:#f0d9bd; color:#9a5a12; }
.foot { margin:6px 12px 14px; background:#f2f5f9; border-radius:9px;
        padding:10px 16px; display:flex; align-items:center; cursor:pointer;
        font-size:13.5px; font-weight:bold; color:#1f3a5f; }
.foot .arrow { margin-left:auto; }
.toast { position:fixed; left:50%; bottom:26px; transform:translateX(-50%);
         background:rgba(28,38,52,.94); color:#fff; font-size:14px;
         border-radius:24px; padding:10px 22px; display:none;
         box-shadow:0 6px 20px rgba(0,0,0,.25); }
.fetchbtn { position:fixed; right:22px; bottom:22px; z-index:60;
            background:#1f3a5f; color:#fff; border:none; border-radius:24px;
            padding:12px 20px; font-size:15px; font-weight:bold;
            cursor:pointer; box-shadow:0 6px 18px rgba(31,58,95,.35); }
.fetchbtn:disabled { opacity:.55; cursor:default; }
.grabbtn { position:fixed; right:22px; bottom:78px; z-index:60;
           background:#fff; color:#1f3a5f; border:1.5px solid #1f3a5f;
           border-radius:24px; padding:11px 18px; font-size:14.5px;
           font-weight:bold; cursor:pointer;
           box-shadow:0 6px 18px rgba(31,58,95,.25); }
.grabbtn:disabled { opacity:.55; cursor:default; }
.fetchbtn, .grabbtn { width:150px; text-align:center; }
.grabbtn::after, .fetchbtn::after {
  content: attr(data-tip); position:absolute; right:calc(100% + 12px);
  top:50%; width:232px; white-space:normal; text-align:left;
  background:#ffb020; color:#231a00; font-size:13.5px; font-weight:700;
  line-height:1.55; padding:9px 12px; border-radius:10px;
  box-shadow:0 8px 22px rgba(0,0,0,.45); opacity:0; pointer-events:none;
  transform:translate(4px, -50%); transition:opacity .15s, transform .15s;
  z-index:70; }
.grabbtn:hover::after, .fetchbtn:hover::after {
  opacity:1; transform:translate(0, -50%); }
.quitbtn { position:fixed; right:22px; bottom:134px; z-index:60;
           width:150px; text-align:center;
           background:#1f3a5f; color:#fff; border:none; border-radius:24px;
           padding:11px 18px; font-size:14px; font-weight:bold;
           cursor:pointer; box-shadow:0 6px 18px rgba(31,58,95,.35); }
.head .rwrap { margin-left:auto; display:flex; align-items:center;
               gap:16px; }
.webbtn { flex:none; white-space:nowrap; background:#fff; color:#1f3a5f;
          font-weight:bold; font-size:15px; border-radius:20px;
          padding:8px 20px; text-decoration:none; cursor:pointer;
          box-shadow:0 2px 8px rgba(0,0,0,.25); }
.homelink { display:inline-block; background:transparent; border:none; border-radius:8px; padding:7px 14px; color:#3c5878; font-weight:600; font-size:14px; text-decoration:none; line-height:1.5; }
.homelink:hover { background:#fff; color:#1f3a5f; box-shadow:0 1px 4px rgba(31,58,95,.15); }
.searchbar { display:flex; gap:10px; padding:14px 22px 2px; }
.searchbar input { flex:1; font-size:16px; padding:11px 18px;
  border:1.5px solid #b9cee8; border-radius:24px; outline:none;
  font-family:inherit; min-width:0; }
.searchbar input:focus { border-color:#1f3a5f; }
.searchbar button { background:#1f3a5f; color:#fff; border:none;
  border-radius:24px; padding:0 28px; font-size:15px; font-weight:bold;
  cursor:pointer; font-family:inherit; flex:none; }
.srow { border-radius:9px; }
.srow.alt { background:#f6f9fc; }
.srow:hover { background:#fff3df; }
.snipline { padding:0 14px 10px 76px; color:#5b6b82; font-size:14px;
  line-height:1.55; margin-top:-5px; }
.snipline .hl { color:#b91c1c; background:#fee2e2; border-radius:4px;
  padding:0 2px; font-weight:bold; }
"""


def _page(title, head_right, note, inner):
    _s = _load_settings()
    kpl_link = ('<a class="homelink" href="javascript:void(0)" '
                'onclick="goNav(\'/kpl\')">📊 开盘啦</a>'
                if _s.get("kpl_enabled", True) else "")
    news_link = ('<a class="homelink" href="javascript:void(0)" '
                 'onclick="goNav(\'/news\')">📰 快讯</a>'
                 if _s.get("news_enabled", True) else "")
    zt_link = ('<a class="homelink" href="javascript:void(0)" '
               'onclick="goNav(\'/zt\')">🔥 涨停复盘</a>'
               if _s.get("zt_enabled", True) else "")
    top_link = ('<a class="homelink" href="javascript:void(0)" '
                'onclick="goNav(\'/top\')">🏆 排行TOP</a>'
                if _s.get("top_enabled", True) else "")
    zsxq_links = (('<a class="homelink" href="javascript:void(0)" '
                   'onclick="goNav(\'/zsxq\')">🪐 星球投研</a>')
                  if _s.get("zsxq_enabled", True) else "")
    hot_link = ('<a class="homelink" href="javascript:void(0)" '
                'onclick="goNav(\'/hot\')">🔥 股票热榜</a>'
                if _s.get("hot_enabled", True) else "")
    art_link = ('<a class="homelink" href="javascript:void(0)" '
                'onclick="goNav(\'/art\')">📰 热门文章</a>'
                if _s.get("art_enabled", True) else "")
    # v104ae（2026-12-16 用户定）：外网隧道地址显示在导航栏
    _tun = ""
    try:
        with open(os.path.join(APP_DIR, "tunnel-url.txt"),
                  encoding="utf-8") as _fh:
            _tun = _fh.read().strip()
    except OSError:
        pass
    nodes_link = ('<a class="homelink" href="javascript:void(0)" '
                  'onclick="goNav(\'/nodes\')">🔗 节点</a>'
                  if _s.get("nodes_enabled", True) else "")
    health_link = ('<a class="homelink" href="javascript:void(0)" '
                   'onclick="goNav(\'/health\')">🩺 健康</a>'
                   if _s.get("health_enabled", True) else "")
    browser_link = ('<a class="homelink" href="javascript:void(0)" '
                    'onclick="goNav(\'/browser\')">🌐 浏览器</a>'
                    if _s.get("browser_enabled", True) else "")
    tun_link = ('<a class="homelink" href="javascript:void(0)" '
                'onclick="goNav(\'/tunnel\')">🌍 外网地址</a>'
                if _tun and _s.get("tunnel_enabled_mod", True) else "")
    return f"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8">
<title>{title}</title>
<style>{_PAGE_CSS}</style></head><body>
<div class="card">
  <div class="head"><div class="ttl">📈 {title}</div>
  <div class="rwrap"><div class="r" id="headright">{head_right}</div><a class="webbtn"
    style="display:none" href="javascript:void(0)"
    onclick="fetch('/webhome')">🌐 网页版主页</a></div></div>
  <div class="note"><a class="homelink" href="javascript:void(0)"
    onclick="goNav('/home')">🏠 导航主页</a><a class="homelink"
    href="javascript:void(0)" onclick="goNav('/')">📈 报告列表</a><a class="homelink"
    href="javascript:void(0)" onclick="goNav('/favs')">⭐ 收藏夹</a>{kpl_link}{news_link}{zt_link}{top_link}{hot_link}{art_link}{zsxq_links}{tun_link}{nodes_link}{health_link}{browser_link}<a class="homelink"
    href="javascript:void(0)"
    onclick="goNav('/settings')">⚙ 设置</a><span class="notehint">{note}</span></div>
  {_update_banner_html()}
  {inner}
</div>
<div class="toast" id="toast"></div>
<button class="grabbtn" id="grabbtn" data-tip="先复制文章链接，再点这里：抓取正文＋评论，存进报告列表" onclick="grabArticle()">🔗 抓文章</button>
<button class="fetchbtn" id="fetchbtn" data-tip="立即拉取最新报告邮件（最近 5 封）" onclick="manualFetch()">↻ 获取邮件</button>
<button class="quitbtn" onclick="goNav('/home')">🏠 主页</button>
<script>
var toastTimer = null;
function goNav(p) {{
  var q = [];
  if (/[?&]panel=1/.test(location.search)) q.push('panel=1');
  if (/[?&]embed=1/.test(location.search)) q.push('embed=1');
  location.href = p + (q.length ? (p.indexOf('?') >= 0 ? '&' : '?') + q.join('&') : '');
}}
function doSearch(f) {{
  var v = f.querySelector('input').value.trim();
  if (!v) return false;
  goNav('/search?q=' + encodeURIComponent(v));
  return false;
}}
function openReport(f) {{
  if (/[?&]panel=1/.test(location.search)) {{
    location.href = '/view?f=' + encodeURIComponent(f) + '&panel=1' +
      (/[?&]embed=1/.test(location.search) ? '&embed=1' : '');
    return;
  }}
  location.href = '/view?f=' + encodeURIComponent(f);
}}
function openInBrowser(f, el) {{
  if (/[?&]embed=1/.test(location.search)) {{
    var t = '';
    var row = (el && el.closest) ? el.closest('.row') : null;
    if (row) {{
      var s = row.querySelector('.subj');
      if (s) t = s.textContent;
    }}
    parent.postMessage({{museTab: f, museTitle: t}}, '*');
    return;
  }}
  if (location.hostname !== 'localhost' && location.hostname !== '127.0.0.1') {{ location.href = '/view?f=' + encodeURIComponent(f); return; }}
  fetch('/popout?f=' + encodeURIComponent(f));
}}
if (/[?&]panel=1/.test(location.search)) {{
  document.querySelectorAll('.newtab').forEach(function(el) {{
    el.style.display = '';
  }});
  document.querySelectorAll('.webbtn').forEach(function(el) {{
    el.style.display = 'inline-block';
  }});
}}
function showToast(msg, ms) {{
  var t = document.getElementById('toast');
  t.textContent = msg;
  t.style.display = 'block';
  clearTimeout(toastTimer);
  toastTimer = setTimeout(function() {{ t.style.display = 'none'; }}, ms || 2600);
}}
function grabArticle() {{
  var old = document.getElementById('grabpanel');
  if (old) {{ old.remove(); return; }}
  var d = document.createElement('div');
  d.id = 'grabpanel';
  d.style.cssText = 'position:fixed;right:22px;bottom:130px;z-index:70;background:#fff;border:1px solid #cbd5e1;border-radius:12px;padding:12px;box-shadow:0 8px 30px rgba(0,0,0,.25);width:min(86vw,340px)';
  d.innerHTML = '<div style="font-size:13px;color:#334155;margin-bottom:8px">粘贴文章链接（留空则用电脑剪贴板）</div>'
    + '<input id="graburl" type="url" inputmode="url" placeholder="https://…" style="width:100%;box-sizing:border-box;padding:10px;border:1px solid #cbd5e1;border-radius:8px;font-size:15px">'
    + '<div style="display:flex;gap:8px;margin-top:10px"><button id="grabgo" style="flex:1;padding:10px;border:0;border-radius:8px;background:#2563eb;color:#fff;font-size:15px">抓取</button>'
    + '<button id="grabcancel" style="padding:10px 14px;border:1px solid #cbd5e1;border-radius:8px;background:#fff;font-size:15px">取消</button></div>';
  document.body.appendChild(d);
  var inp = document.getElementById('graburl');
  inp.focus();
  document.getElementById('grabcancel').onclick = function(){{ d.remove(); }};
  document.getElementById('grabgo').onclick = function(){{
    var u = inp.value.trim();
    var b = document.getElementById('grabbtn');
    d.remove();
    if (b) {{ b.disabled = true; b.textContent = '抓取中…'; }}
    fetch('/grab' + (u ? ('?url=' + encodeURIComponent(u)) : '')).then(function(r){{ return r.json(); }})
      .then(function(j){{
        if (b) {{ b.disabled = false; b.textContent = '🔗 抓文章'; }}
        if (j.ok) {{ showToast('已抓取：《' + j.title + '》，正在打开…', 1800);
          setTimeout(function(){{ goNav('/report'); }}, 1000); }}
        else {{ showToast(j.msg || '抓取失败', 4500); }}
      }}, function(){{
        if (b) {{ b.disabled = false; b.textContent = '🔗 抓文章'; }}
        showToast('抓取失败，稍后再试', 3000);
      }});
  }};
}}
function delReport(qf, btn) {{
  if (btn.dataset.arm) {{
    fetch('/del?f=' + qf).then(function(r) {{ return r.json(); }})
      .then(function(j) {{
        if (j.ok) {{
          showToast('已删除');
          setTimeout(function() {{ location.reload(); }}, 500);
        }} else {{ showToast('删除失败'); }}
      }}, function() {{ showToast('删除失败'); }});
    return;
  }}
  btn.dataset.arm = '1';
  var old = btn.textContent;
  btn.textContent = '确认删除？';
  btn.style.background = '#dc2626';
  btn.style.color = '#fff';
  btn.style.borderColor = '#dc2626';
  setTimeout(function() {{
    btn.dataset.arm = '';
    btn.textContent = old;
    btn.style.background = '';
    btn.style.color = '';
    btn.style.borderColor = '';
  }}, 2600);
}}
var _reportCount = null;
setInterval(function() {{
  if (location.pathname !== '/' && location.pathname !== '/home') return;
  fetch('/api/count').then(function(r) {{ return r.json(); }})
    .then(function(s) {{
      if (_reportCount === null) {{ _reportCount = s.count; return; }}
      if (s.count > _reportCount) {{
        showToast('新到报告，正在刷新…', 1600);
        setTimeout(function() {{ location.reload(); }}, 900);
      }}
    }}).catch(function() {{}});
}}, 30000);
function manualFetch() {{
  var b = document.getElementById('fetchbtn');
  b.disabled = true;
  b.textContent = '获取中…';
  fetch('/fetch').then(function() {{ pollFetch(b); }},
                       function() {{ pollFetch(b); }});
}}
function pollFetch(b) {{
  fetch('/fetch-status').then(function(r) {{ return r.json(); }})
    .then(function(s) {{
      if (s.running) {{
        setTimeout(function() {{ pollFetch(b); }}, 2500);
        return;
      }}
      b.disabled = false;
      b.textContent = '↻ 获取邮件';
      if (s.new > 0) {{
        showToast('新到 ' + s.new + ' 份报告，正在刷新…', 1600);
        setTimeout(function() {{ location.reload(); }}, 900);
      }} else if (s.new === 0) {{
        showToast('没有新邮件');
      }} else {{
        showToast('获取失败，稍后再试');
      }}
    }}, function() {{
      setTimeout(function() {{ pollFetch(b); }}, 3000);
    }});
}}
function quitService() {{
  if (!confirm('退出报告服务？退出后就不再自动下载新报告了。')) return;
  var done = function() {{
    showToast('服务已退出，这个页面可以关了', 5000);
  }};
  fetch('/quit').then(done, done);
}}
function fitFrame(fr) {{
  try {{
    var d = fr.contentDocument;
    if (!d || !d.body) return;
    var h = Math.max(d.documentElement.scrollHeight,
                     d.body.scrollHeight);
    fr.style.height = Math.max(200, Math.min(h + 4, 1100)) + 'px';
    if (!fr._fit2) {{
      fr._fit2 = 1;
      setTimeout(function() {{ fitFrame(fr); }}, 600);
    }}
  }} catch (e) {{}}
}}
function toggleRow(el) {{
  var row = el.closest ? (el.closest('.row') || el.closest('.zrow')) : null;
  if (!row) return;
  var panel = row.nextElementSibling;
  if (!panel || !panel.classList.contains('xpanel')) return;
  if (panel.style.display !== 'none') {{
    panel.style.display = 'none';
    row.classList.remove('open');
  }} else {{
    panel.style.display = 'block';
    row.classList.add('open');
    var fr = panel.querySelector('iframe');
    if (fr && !fr.getAttribute('src'))
      fr.setAttribute('src', fr.getAttribute('data-src'));
  }}
}}
function toggleOrder(btn) {{
  var bar = btn.closest ? btn.closest('.datebar') : null;
  var rows = bar ? bar.nextElementSibling : null;
  if (!rows || !rows.classList.contains('rows')) return;
  var items = [];
  var kids = rows.children;
  for (var i = 0; i < kids.length; i++) {{
    if (kids[i].classList.contains('xpanel') && items.length)
      items[items.length - 1].push(kids[i]);
    else items.push([kids[i]]);
  }}
  items.reverse();
  for (var j = 0; j < items.length; j++)
    for (var k = 0; k < items[j].length; k++)
      rows.appendChild(items[j][k]);
  var asc = btn.getAttribute('data-asc') === '1';
  btn.setAttribute('data-asc', asc ? '0' : '1');
  btn.textContent = asc ? '⇅ 倒序' : '⇅ 正序';
  try {{ localStorage.setItem('reportOrderAsc', asc ? '0' : '1'); }} catch (e) {{}}
}}
function applySavedOrder() {{
  var asc = '0';
  try {{ asc = localStorage.getItem('reportOrderAsc') || '0'; }} catch (e) {{}}
  if (asc !== '1') return;
  var btns = document.querySelectorAll('.ordbtn');
  for (var i = 0; i < btns.length; i++) toggleOrder(btns[i]);
}}
if (document.readyState === 'loading')
  document.addEventListener('DOMContentLoaded', applySavedOrder);
else applySavedOrder();
function filterCat(btn) {{
  var cat = btn.getAttribute('data-cat');
  var items = document.querySelectorAll('.sideitem');
  for (var i = 0; i < items.length; i++)
    items[i].classList.toggle('active', items[i] === btn);
  var rows = document.querySelectorAll('.rows .row');
  for (var j = 0; j < rows.length; j++) {{
    var rc = rows[j].getAttribute('data-cat');
    var show = cat === '全部' ? rc !== '买点·黄线' : rc === cat;
    rows[j].style.display = show ? '' : 'none';
    var nx = rows[j].nextElementSibling;
    while (nx && (nx.classList.contains('xpanel') ||
                  nx.classList.contains('rowsub'))) {{
      nx.style.display = show ? '' : 'none';
      nx = nx.nextElementSibling;
    }}
  }}
  var bars = document.querySelectorAll('.datebar');
  for (var k = 0; k < bars.length; k++) {{
    var box = bars[k].nextElementSibling, any = false;
    if (box) {{
      var rs = box.querySelectorAll('.row');
      for (var t = 0; t < rs.length; t++)
        if (rs[t].style.display !== 'none') {{ any = true; break; }}
    }}
    bars[k].style.display = any ? '' : 'none';
    if (box) box.style.display = any ? '' : 'none';
  }}
  try {{ localStorage.setItem('reportCat', cat); }} catch (e) {{}}
}}
function applySavedCat() {{
  var cat = '全部';
  try {{ cat = localStorage.getItem('reportCat') || '全部'; }} catch (e) {{}}
  var btns = document.querySelectorAll('.sideitem');
  for (var i = 0; i < btns.length; i++)
    if (btns[i].getAttribute('data-cat') === cat) {{ filterCat(btns[i]); return; }}
}}
if (document.readyState === 'loading')
  document.addEventListener('DOMContentLoaded', applySavedCat);
else applySavedCat();
function reveal(f, name) {{
  fetch('/reveal?f=' + encodeURIComponent(f)).then(function(r) {{
    var t = document.getElementById('toast');
    t.textContent = r.ok ? ('已在访达定位源文件：' + name)
                         : '定位失败，文件可能已被移动';
    t.style.display = 'block';
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function() {{ t.style.display = 'none'; }}, 2600);
  }});
}}
</script>
</body></html>"""


def _datebar(date_s, count):
    # v104：倒序/正序切换（2026-12-15 用户定：看当天最早的不方便）
    return (f'<div class="datebar"><span class="d">{date_s}</span>'
            f'<span class="cnt">共 {count} 份</span>'
            f'<button class="ordbtn" onclick="toggleOrder(this)" '
            f'title="切换当天报告顺序">⇅ 倒序</button>'
            f'<div class="line"></div></div>')


def _rows_html(entries):
    return ('<div class="rows">' + "".join(
        _row_html(e, alt=(i % 2 == 1))
        for i, e in enumerate(entries)) + "</div>")


def _grouped(entries):
    groups = {}
    for e in entries:
        groups.setdefault(e["date"], []).append(e)
    return groups



def _open_direct(req, timeout=25):
    """直连打开 URL，不走系统代理：抓取的都是国内站点（微信、
    图床、淘股吧），挂着 Clash 系统代理反而会把请求送死——
    2026-11-07 实测图片在他的 Mac 上全丢，头号嫌疑就是代理。"""
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler({}))
    try:
        return opener.open(req, timeout=timeout)
    except Exception:
        # 直连不通再回退系统默认（含系统代理），两条路都试过
        return urllib.request.urlopen(req, timeout=timeout)


def _localize_images(frag, base_url, date_s, stem):
    """把文章里的远程图片下载到本地（带文章页作 Referer，绕开图床
    防盗链），frag 里的地址换成本地 /files/ 路径；下不到的保持原样。"""
    import html as _html
    found = []
    for m in re.finditer(r'<img src="(https?://[^"]+)"', frag):
        if m.group(1) not in found:
            found.append(m.group(1))
    if not found:
        return frag
    imgdir = os.path.join(reports_root(), date_s, "artimg")
    for i, esc_url in enumerate(found[:40]):
        try:
            req = urllib.request.Request(
                _html.unescape(esc_url),
                headers={"User-Agent": "Mozilla/5.0 (Macintosh; Intel "
                                       "Mac OS X 10_15_7) "
                                       "AppleWebKit/605.1.15 (KHTML, "
                                       "like Gecko) Version/14.1.2 "
                                       "Safari/605.1.15",
                         "Referer": base_url})
            with _open_direct(req, timeout=12) as resp:
                data = resp.read()
                ctype = resp.headers.get_content_type()
            if len(data) < 100 or len(data) > 8 * 1024 * 1024:
                continue
            ext = {"image/jpeg": "jpg", "image/png": "png",
                   "image/gif": "gif", "image/webp": "webp"}.get(ctype)
            if not ext:
                mu = re.search(r"\.(jpg|jpeg|png|gif|webp)([?#]|$)",
                               esc_url, re.I)
                ext = (mu.group(1).lower().replace("jpeg", "jpg")
                       if mu else "jpg")
            os.makedirs(imgdir, exist_ok=True)
            name = f"{stem}-{i + 1}.{ext}"
            with open(os.path.join(imgdir, name), "wb") as fh:
                fh.write(data)
            frag = frag.replace(
                f'src="{esc_url}"',
                f'src="/files/{date_s}/artimg/{name}"')
        except Exception:
            # 下载失败别留远程原址（图床按 Referer 防盗链，
            # 本地页里多半裂图）——改走 /img 代理，浏览时重取
            frag = frag.replace(
                f'src="{esc_url}"',
                f'src="/img?u={quote(esc_url, safe="")}'
                f'&r={quote(base_url, safe="")}"')
            continue
    return frag


def delete_entry(rel):
    with LOCK:
        mlist = load_manifest()
        gone, keep = None, []
        for e in mlist:
            if gone is None and rel in (e.get("full"), e.get("body")):
                gone = e
            else:
                keep.append(e)
        if gone is None:
            return False
        save_manifest(keep)
    root = os.path.realpath(reports_root())
    for key in ("full", "body"):
        r = gone.get(key)
        if not r:
            continue
        p = os.path.realpath(os.path.join(root, r))
        if p.startswith(root) and os.path.isfile(p):
            try:
                os.remove(p)
            except OSError:
                pass
    full = gone.get("full") or ""
    if "/" in full:
        date_s, fname = full.rsplit("/", 1)
        stem = fname[:-5] if fname.endswith(".html") else fname
        imgdir = os.path.join(root, date_s, "artimg")
        if os.path.isdir(imgdir):
            for fn in os.listdir(imgdir):
                if fn.startswith(stem + "-"):
                    try:
                        os.remove(os.path.join(imgdir, fn))
                    except OSError:
                        pass
    return True


def _nav_suffix(qs):
    parts = []
    if qs.get("panel", [""])[0] == "1":
        parts.append("panel=1")
    if qs.get("embed", [""])[0] == "1":
        parts.append("embed=1")
    return ("&" + "&".join(parts)) if parts else ""


_FAVCATS_PATH = os.path.join(APP_DIR, "fav_cats.json")


def _fav_cat_clean(name):
    n = re.sub(r"['\"<>&]", "", str(name or "")).strip()
    return n[:24]


def _fav_cats(mlist=None):
    cats = []
    try:
        with open(_FAVCATS_PATH, encoding="utf-8") as fh:
            reg = json.load(fh)
        if isinstance(reg, list):
            cats = [str(x) for x in reg if str(x).strip()]
    except Exception:
        pass
    if mlist:
        for e in mlist:
            if e.get("fav") and e["fav"] not in cats:
                cats.append(e["fav"])
    return cats


def _fav_cats_save(cats):
    try:
        with open(_FAVCATS_PATH, "w", encoding="utf-8") as fh:
            json.dump(cats, fh, ensure_ascii=False)
    except Exception:
        pass


def _hl_agg_items(manifest):
    """渲染时聚合 annotations.json 里的全部划重点（不复制数据、不
    写收藏注册表）：返回 [{date, subj, rel, q, hid}]，按文档日期
    倒序。标题/日期优先取清单条目，清单里没有的从路径推断。"""
    by_rel = {}
    for e in manifest:
        for k in ("full", "body"):
            if e.get(k) and e[k] not in by_rel:
                by_rel[e[k]] = e
    items = []
    for key, doc in _annot_load_all().items():
        hls = (doc or {}).get("hl") or []
        if not hls:
            continue
        e = by_rel.get(key)
        if e:
            date = e.get("date") or ""
            subj = e.get("subject") or key
        else:
            m = re.match(r"^(\d{4}-\d{2}-\d{2})/", key)
            date = m.group(1) if m else ""
            subj = key.rsplit("/", 1)[-1]
        for x in hls:
            if isinstance(x, dict) and (x.get("q") or "").strip():
                items.append({"date": date, "subj": subj, "rel": key,
                              "q": x["q"], "hid": x.get("id") or ""})
    items.sort(key=lambda it: it["date"], reverse=True)
    return items


def _tunnel_log_block():
    """v104al（2026-12-16 用户定）：隧道日志＋重启按钮。"""
    lines = []
    try:
        with open(_TUNNEL_LOG, encoding="utf-8", errors="replace") as fh:
            lines = fh.readlines()[-40:]
    except OSError:
        pass
    logtxt = "".join(lines).replace("<", "&lt;") or "暂无日志"
    return ('<div style="padding:16px 22px">'
            '<pre style="margin-top:12px;background:#0f1c2e;color:#cfe3ff;'
            'padding:12px;border-radius:8px;font-size:12px;'
            'max-height:320px;overflow:auto;white-space:pre-wrap">'
            + logtxt + '</pre></div>')


def render_browser(url):
    """v104ax（2026-12-16 用户定）：借 Mac 网络的简易浏览器页，
    外网密码保护（已有 Basic 登录）。"""
    bar = ('<div style="padding:14px 22px;display:flex;gap:10px">'
           '<button onclick="history.back()" style="padding:9px 14px;'
           'border-radius:16px;border:1px solid #c8d2dd;background:#fff;'
           'cursor:pointer">←</button>'
           '<button onclick="history.forward()" style="padding:9px 14px;'
           'border-radius:16px;border:1px solid #c8d2dd;background:#fff;'
           'cursor:pointer">→</button>'
           '<button onclick="location.reload()" style="padding:9px 14px;'
           'border-radius:16px;border:1px solid #c8d2dd;background:#fff;'
           'cursor:pointer">↻</button>'
           '<input id="burl" value="' + (url or "") + '" '
           'onkeydown="if(event.key===\'Enter\')goBrowser()" '
           'placeholder="输入网址，如 https://muse.ai" '
           'style="flex:1;padding:9px 14px;border:1px solid #c8d2dd;'
           'border-radius:16px">'
           '<button onclick="location.href=\'/browser?url=\'+'
           'encodeURIComponent(document.getElementById(\'burl\').value)" '
           'style="padding:9px 18px;border-radius:16px;border:none;'
           'background:#22344d;color:#fff;cursor:pointer">打开</button>'
           '<script>function goBrowser(){var v=document.getElementById'
           '(\'burl\').value.trim();if(!v)return;'
           'if(!/^[a-z]+:\\/\\//i.test(v)&&!/^[^\\s]+\\.[a-z]{2,}/i'
           '.test(v))v=\'https://www.google.com/search?q=\'+'
           'encodeURIComponent(v);location.href=\'/browser?url=\'+'
           'encodeURIComponent(v);}</script>'
           '<button onclick="location.href=\'/browser?url=\'+'
           'encodeURIComponent(\'https://muse.ai\')" '
           'style="padding:9px 18px;border-radius:16px;border:none;'
           'background:#1e8449;color:#fff;cursor:pointer">Muse</button></div>')
    if not url:
        url = "https://www.google.com"
    if not re.match(r"https?://", url):
        url = "https://" + url
    _host = urllib.parse.urlparse(url).hostname or ""
    if _host in ("localhost",) or re.match(
            r"(127\.|192\.168\.|10\.|172\.(1[6-9]|2\d|3[01])\.)",
            _host):
        return _page("🌐 浏览器", "", "", bar +
                     '<div style="padding:0 22px;color:#b91c1c">'
                     '不许访问局域网地址。</div>')
    try:
        req = urllib.request.Request(url, headers={
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X "
                          "10_15_7) AppleWebKit/537.36 Chrome/120 "
                          "Safari/537.36"})
        with urllib.request.urlopen(req, timeout=25) as r:
            ctype = r.headers.get("Content-Type", "")
            body = r.read(3 * 1024 * 1024)
            final = r.geturl()
        if "text/html" not in ctype:
            inner = bar + ('<div style="padding:0 22px">非网页内容：'
                           + ctype + '</div>')
            return _page("🌐 浏览器", "", "", inner)
        html = body.decode("utf-8", "replace")
        def _rw(m):
            attr, q, u = m.group(1), m.group(2), m.group(3)
            if u.startswith(("javascript:", "#", "data:", "mailto:")):
                return m.group(0)
            absu = urllib.parse.urljoin(final, u)
            return (attr + "=" + q + "/browser?url="
                    + urllib.parse.quote(absu, safe="") + q)
        html = re.sub(r'(href|src|action)=(["\'])([^"\']+)\2', _rw, html)
        inner = bar + ('<iframe sandbox="allow-scripts allow-forms '
                       'allow-same-origin" style="width:100%;height:78vh;'
                       'border:0;background:#fff" srcdoc="'
                       + html.replace("&", "&amp;").replace('"', "&quot;")
                       + '"></iframe>')
        return _page("🌐 浏览器", "", final, inner)
    except Exception as exc:
        inner = bar + ('<div style="padding:0 22px;color:#b91c1c">'
                       '打开失败：' + str(exc)[:200] + '</div>')
        return _page("🌐 浏览器", "", "", inner)


_HEALTH_EXTRA_CACHE = [0.0, None]  # v124：健康页新增检查 60 秒内存缓存


def _health_extra_rows():
    """v124 健康页新增七行（用户 2026-12-19 点名）：只在打开
    健康页时算，60 秒内存缓存，单项 subprocess 超时 ≤2 秒，
    不进任何定时循环、不增加盘中刷新负担；tailscale CLI
    慢/失败走进程+接口推断兜底。"""
    now = time.time()
    if _HEALTH_EXTRA_CACHE[1] is not None \
            and now - _HEALTH_EXTRA_CACHE[0] < 60:
        return _HEALTH_EXTRA_CACHE[1]
    rows = []
    def add(name, ok, detail, level=None):
        rows.append((name, ok, detail, level))
    # m1/m2 刷新状态（v124，用户 2026-12-19 点名）
    try:
        st = load_json(_MUSE_STRONG_STATE, {}) or {}
        codes = st.get("codes") or {}
        if isinstance(codes, list):
            codes = {"muse": codes}
        union = set(codes.get("muse") or []) \
            | set(codes.get("m2_all") or codes.get("m2") or []) \
            | set(codes.get("chengjie") or [])
        missing = sum(1 for n in (st.get("m1_missing") or {}).values()
                      if isinstance(n, (int, float)) and n > 0)
        cache = load_json(_M1_MA5_CACHE, {}) or {}
        cached = len(union & set((cache.get("closes") or {}).keys())) \
            if cache.get("date") == st.get("date") else 0
        last = st.get("m1_last_refresh") or ""
        cov = cached / len(union) if union else 0
        detail = (f"上次刷新 {last or '暂无记录'}"
                  f" / 缺数据 {missing} 只"
                  f" / MA5 缓存 {cached}/{len(union)} 只")
        if not last:
            add("m1/m2 刷新", False, detail + "（盘后/未刷新）",
                level="warn")
        elif missing >= 10 or (union and cov < 0.7):
            add("m1/m2 刷新", False, detail)
        elif missing > 0 or (union and cov < 0.95):
            add("m1/m2 刷新", False, detail, level="warn")
        else:
            add("m1/m2 刷新", True, detail)
    except Exception as exc:
        add("m1/m2 刷新", False, str(exc)[:80])
    # 东财云同步上次成功（v124；自然时间 >36 小时标黄，
    # 盘后/周末不误报）
    try:
        cs = load_json(os.path.join(APP_DIR, "cloud-sync-state.json"),
                       {}) or {}
        last = cs.get("last") or ""
        if not last:
            add("东财云同步", False, "暂无记录", level="warn")
        else:
            age_h = (datetime.now(LOCAL_TZ)
                     - datetime.strptime(last, "%Y-%m-%d %H:%M:%S")
                     .replace(tzinfo=LOCAL_TZ)).total_seconds() / 3600
            add("东财云同步", age_h <= 36,
                f"上次成功 {last}"
                + (f"（{cs.get('last_group')}）"
                   if cs.get("last_group") else ""),
                level="warn" if age_h > 36 else None)
    except Exception as exc:
        add("东财云同步", False, str(exc)[:80])
    # 磁盘剩余空间（v124；<10G 红、<20G 黄）
    try:
        free_gb = shutil.disk_usage("/").free / 1e9
        add("磁盘剩余", free_gb >= 10, f"{free_gb:.1f} GB",
            level="warn" if 10 <= free_gb < 20 else None)
    except Exception as exc:
        add("磁盘剩余", False, str(exc)[:80])
    # 服务运行时长（v124）
    try:
        up = int(time.time() - _BOOT_TS)
        boot = datetime.fromtimestamp(_BOOT_TS, LOCAL_TZ) \
            .strftime("%Y-%m-%d %H:%M:%S")
        add("服务运行", True,
            f"启动 {boot}，已运行 {up // 86400} 天"
            f" {up % 86400 // 3600} 小时 {up % 3600 // 60} 分")
    except Exception as exc:
        add("服务运行", False, str(exc)[:80])
    # 订阅源 Clash 导入上次结果（v124；读导入脚本日志）
    try:
        _logp = os.path.expanduser(
            "~/Library/Logs/subs-clash-import.log")
        _hit = ""
        with open(_logp, encoding="utf-8", errors="replace") as fh:
            for _line in fh:
                if "已导入 订阅源-" in _line:
                    _hit = _line.strip()
        if _hit:
            _m = re.match(r"(\d{4}-\d{2}-\d{2}) (\d{2}:\d{2})"
                          r".*已导入 (订阅源-\d{4}-\d{2}-\d{2})"
                          r".*节点约 (\d+) 个", _hit)
            if _m:
                _age_d = (datetime.now(LOCAL_TZ).date()
                          - datetime.strptime(_m.group(1), "%Y-%m-%d")
                          .date()).days
                add("订阅源 Clash 导入", _age_d <= 2,
                    f"{_m.group(1)} {_m.group(2)} 已导入"
                    f" {_m.group(3)}，节点约 {_m.group(4)} 个",
                    level="warn" if _age_d > 2 else None)
            else:
                add("订阅源 Clash 导入", True, _hit[:80])
        else:
            add("订阅源 Clash 导入", False, "日志无导入记录",
                level="warn")
    except Exception as exc:
        add("订阅源 Clash 导入", False, f"取不到（{str(exc)[:60]}）",
            level="warn")
    # 东财经典版 + Hammerspoon 是否在运行（v124；点股票名
    # 跳东财靠这两个，未运行标黄）
    try:
        def _running(args):
            try:
                return subprocess.run(args, capture_output=True,
                                      timeout=2).returncode == 0
            except Exception:
                return False
        _em_on = _running(["pgrep", "-f", "东方财富经典版"])
        _hs_on = _running(["pgrep", "-x", "Hammerspoon"])
        add("东财/Hammerspoon", _em_on and _hs_on,
            f"东财经典版 {'运行中' if _em_on else '未运行'}"
            f" / Hammerspoon {'运行中' if _hs_on else '未运行'}",
            level=None if (_em_on and _hs_on) else "warn")
    except Exception as exc:
        add("东财/Hammerspoon", False, str(exc)[:80], level="warn")
    # Tailscale 组网状态（v124；离线标黄）
    try:
        _ts_detail = ""
        _ts_on = False
        for _cli in ("/usr/local/bin/tailscale",
                     "/Applications/Tailscale.app/Contents/MacOS/"
                     "Tailscale"):
            if not os.path.exists(_cli):
                continue
            try:
                _r = subprocess.run(
                    [_cli, "status", "--json"],
                    capture_output=True, timeout=2, text=True,
                    env={**os.environ,
                         "HOME": os.path.expanduser("~")})
                _j = json.loads(_r.stdout or "{}")
                _ips = [i for i in (_j.get("TailscaleIPs") or [])
                        if i.startswith("100.")]
                _ts_on = _j.get("BackendState") == "Running"
                _ts_detail = (f"{'在线' if _ts_on else '离线'}"
                              f"（{_j.get('BackendState', '?')}）"
                              + (f" 组网 IP {_ips[0]}" if _ips else ""))
                break
            except Exception:
                continue
        if not _ts_detail:
            # CLI 取不到：退到进程 + 100.x 接口地址
            _proc = subprocess.run(["pgrep", "-f", "Tailscale"],
                                   capture_output=True,
                                   timeout=2).returncode == 0
            _ifc = subprocess.run(["ifconfig"], capture_output=True,
                                  timeout=2, text=True).stdout
            _m = re.search(r"inet (100\.\d+\.\d+\.\d+)", _ifc)
            if _proc or _m:
                _ts_on = bool(_proc and _m)
                _ts_detail = (f"{'在线' if _ts_on else '状态不明'}"
                              + (f" 组网 IP {_m.group(1)}" if _m else "")
                              + "（进程/接口推断）")
            else:
                _ts_detail = "取不到"
        add("Tailscale 组网", _ts_on, _ts_detail,
            level=None if _ts_on else "warn")
    except Exception as exc:
        add("Tailscale 组网", False, f"取不到（{str(exc)[:60]}）",
            level="warn")
    _HEALTH_EXTRA_CACHE[0] = now
    _HEALTH_EXTRA_CACHE[1] = rows
    return rows


def render_health():
    """v104at（2026-12-16 用户点选）：服务健康页。"""
    rows = []
    def add(name, ok, detail, level=None):
        # level: None 按 ok 绿/红；"warn" 黄灯（v124）
        rows.append((name, ok, detail, level))
    # 隧道
    tun = ""
    try:
        with open(_TUNNEL_URL_PATH, encoding="utf-8") as fh:
            tun = fh.read().strip()
    except OSError:
        pass
    alive = False
    try:
        with open(os.path.join(APP_DIR, "tunnel.pid"),
                  encoding="utf-8") as fh:
            os.kill(int(fh.read().strip()), 0)
        alive = True
    except Exception:
        pass
    add("外网隧道（Cloudflare）", bool(tun and alive), tun or "未起来")
    _na = ""
    try:
        with open(os.path.join(APP_DIR, "natapp-url.txt"),
                  encoding="utf-8") as fh:
            _na = fh.read().strip()
    except OSError:
        pass
    if not _na:
        try:
            with open(os.path.join(APP_DIR, "natapp.log"),
                      encoding="utf-8", errors="replace") as fh:
                _m = re.findall(r"https?://[a-z0-9]+\.natappfree\.cc",
                                fh.read())
                _na = _m[-1] if _m else ""
        except OSError:
            pass
    add("外网隧道（natapp）", bool(_na), _na or "未起来")
    add("外网密码", bool((CFG or {}).get("web_password")),
        "已设置" if (CFG or {}).get("web_password") else "免密")
    # 邮件
    try:
        with LOCK:
            manifest = load_manifest()
        latest = max((e.get("date", "") + " " + e.get("time", "")
                      for e in manifest), default="—")
        add("报告邮件", bool(manifest),
            f"共 {len(manifest)} 份，最新 {latest}")
    except Exception as exc:
        add("报告邮件", False, str(exc)[:80])
    # muse/m2
    try:
        st = load_json(_MUSE_STRONG_STATE, {}) or {}
        codes = st.get("codes") or {}
        add("东财 muse/m2/m1 池", bool(codes),
            f"{st.get('date','—')} muse {len(codes.get('muse') or [])} 只"
            f" / m2 {len(codes.get('m2') or [])}"
            f"/{len(codes.get('m2_all') or codes.get('m2') or [])} 只"
            f" / m1 {len(codes.get('m1') or [])} 只")
    except Exception as exc:
        add("东财 muse/m2/m1 池", False, str(exc)[:80])
    rows.extend(_health_extra_rows())
    add("东财 Cookie", bool(_chrome_em_cookie()), "Chrome 自动读取")
    _ust = _update_state()
    add("报告服务版本", True,
        f"v{VERSION}" + (f"（有新版本 v{_ust.get('version')} 待更新）"
                         if _ust.get("status") == "available"
                         and int(_ust.get("version") or 0) > VERSION
                         else ""))
    # 令牌
    stg = _load_settings()
    for name, key in (("知识星球令牌", "zsxq_token"),
                      ("雪球 Cookie", "xq_token"),
                      ("淘股吧 Cookie", "tgb_token"),
                      ("韭研 Cookie", "jy_token")):
        v = (stg.get(key) or "").strip()
        add(name, bool(v), "已保存" if v else "未保存")
    # 星球投喂（逻辑线邮件桥）
    try:
        _push = _zsxq_push_status_text()
        add("星球投喂", bool(_push) and "已关闭" not in _push,
            _push or "状态未知")
    except Exception as exc:
        add("星球投喂", False, str(exc)[:80])
    # 节点
    nd = load_json(os.path.join(APP_DIR, "nodes-latest.json"), {}) or {}
    add("订阅节点", bool(nd.get("urls")),
        f"{nd.get('date','—')} {len(nd.get('urls') or [])} 条")
    inner = "".join(
        '<div style="padding:10px 22px;display:flex;gap:12px;'
        'border-bottom:1px solid #e5eaf1;align-items:center">'
        f'<span>{"🟡" if level == "warn" else "🟢" if ok else "🔴"}</span>'
        f'<b style="width:190px;white-space:nowrap">{name}</b>'
        f'<span style="color:#41546e;word-break:break-all;flex:1">{detail}</span>'
        + (('<button onclick="navigator.clipboard.writeText(\''
            + detail + '\');this.textContent=\'已复制\'" '
            'style="padding:6px 14px;border-radius:14px;'
            'border:1px solid #c8d2dd;background:#fff;'
            'cursor:pointer">复制</button>'
            '<a href="' + detail + '" target="_blank" '
            'style="padding:6px 14px;border-radius:14px;'
            'border:1px solid #c8d2dd;background:#fff;color:#22344d;'
            'text-decoration:none">🌐 浏览器打开</a>')
           if detail.startswith('http') else '')
        + '</div>' for name, ok, detail, level in rows)
    return _page("🩺 服务健康", "", "各部件状态，红了就是那块挂了。", inner)


def render_tunnel():
    """v104ah（2026-12-16 用户定）：外网地址页内显示＋复制，
    同节点页样式，不直接跳外网。"""
    url = ""
    try:
        with open(os.path.join(APP_DIR, "tunnel-url.txt"),
                  encoding="utf-8") as fh:
            url = fh.read().strip()
    except OSError:
        pass
    if not url:
        inner = '<div style="padding:22px">隧道还没起来。</div>'
    else:
        inner = ('<div style="padding:10px 22px;display:flex;gap:10px;'
                 'align-items:center;border-bottom:1px solid #e5eaf1">'
                 '<code style="flex:1;word-break:break-all;'
                 'font-size:13px">' + url + '</code>'
                 '<button onclick="navigator.clipboard.writeText(this.'
                 'previousSibling.textContent);this.textContent='
                 "'已复制'\" "
                 'style="padding:6px 14px;border-radius:14px;'
                 'border:1px solid #c8d2dd;background:#fff;'
                 'cursor:pointer">复制</button>'
                 '<a href="' + url + '" target="_blank" '
                 'style="padding:6px 14px;border-radius:14px;'
                 'border:1px solid #c8d2dd;background:#fff;color:#22344d;'
                 'text-decoration:none">🌐 浏览器打开</a></div>')
    _na = ""
    try:
        with open(os.path.join(APP_DIR, "natapp.log"),
                  encoding="utf-8", errors="replace") as fh:
            _m = re.findall(r"https?://[a-z0-9]+\.natappfree\.cc",
                            fh.read())
            _na = _m[-1] if _m else ""
    except OSError:
        pass
    if _na:
        inner += ('<div style="padding:10px 22px;display:flex;gap:10px;'
                  'align-items:center;border-bottom:1px solid #e5eaf1">'
                  '<span>natapp：</span><code style="flex:1;'
                  'word-break:break-all;font-size:13px">' + _na
                  + '</code>'
                  '<button onclick="navigator.clipboard.writeText(this.'
                  'previousSibling.textContent);this.textContent='
                  "'已复制'\" "
                  'style="padding:6px 14px;border-radius:14px;'
                  'border:1px solid #c8d2dd;background:#fff;'
                  'cursor:pointer">复制</button>'
                  '<a href="' + _na + '" target="_blank" '
                  'style="padding:6px 14px;border-radius:14px;'
                  'border:1px solid #c8d2dd;background:#fff;color:#22344d;'
                  'text-decoration:none">🌐 浏览器打开</a></div>')
    inner += ('<div style="padding:16px 22px;display:flex;gap:10px">'
              '<a href="/download/apk" style="padding:8px 16px;'
              'background:#22344d;color:#fff;border-radius:16px;'
              'text-decoration:none">📱 下载安卓客户端</a>'
              '<a href="/download/windows" style="padding:8px 16px;'
              'background:#22344d;color:#fff;border-radius:16px;'
              'text-decoration:none">🪟 下载 Windows 客户端</a></div>'
              '<div style="padding:0 22px 16px;color:#5b6b82;'
              'font-size:13px">装好后把上面地址填进去；地址变了'
              '改一下即可。</div>')
    inner += _tunnel_log_block()
    _acc = []
    try:
        with open(os.path.join(APP_DIR, "access.log"),
                  encoding="utf-8", errors="replace") as fh:
            _acc = fh.readlines()[-40:]
    except OSError:
        pass
    inner += ('<div style="padding:16px 22px"><b>外网访问日志</b>'
              '<pre style="margin-top:10px;background:#0f172a;color:#cbd5e1;'
              'padding:12px;border-radius:8px;font-size:12px;'
              'max-height:300px;overflow:auto;white-space:pre-wrap">'
              + ("".join(_acc).replace("<", "&lt;") or "暂无外网访问")
              + '</pre></div>')
    return _page("🌍 外网地址", "", "当前隧道地址，变了会邮件通知。", inner)


def render_nodes():
    """v104af：最新订阅节点链接页（每日订阅邮件附件解析）。
    v104ag：nodes-latest.json 还没有时（装包前当天的订阅邮件
    已处理过、不会重跑），从清单里最新一封每日订阅的完整版页
    回填，不用等今晚 0 点下一封。"""
    data = {}
    try:
        with open(os.path.join(APP_DIR, "nodes-latest.json"),
                  encoding="utf-8") as fh:
            data = json.load(fh)
    except Exception:
        pass
    urls = data.get("urls") or []
    if not urls:
        try:
            with LOCK:
                manifest = load_manifest()
            subs = [e for e in manifest
                    if e.get("full")
                    and _SUB_MAIL_RE.match(e.get("subject") or "")]
            subs.sort(key=lambda e: (e.get("date", ""),
                                     e.get("time", "")),
                      reverse=True)
            if subs:
                e = subs[0]
                with open(os.path.join(reports_root(), e["full"]),
                          encoding="utf-8") as fh:
                    found = re.findall(
                        r"https?://[^\s\"'<>]+", fh.read())
                urls = list(dict.fromkeys(
                    u.replace("&amp;", "&") for u in found))
                if urls:
                    data = {"date": e.get("date", ""),
                            "time": e.get("time", ""),
                            "subject": e.get("subject", ""),
                            "urls": urls}
                    with open(os.path.join(APP_DIR,
                                           "nodes-latest.json"),
                              "w", encoding="utf-8") as fh:
                        json.dump(data, fh, ensure_ascii=False)
        except Exception:
            pass
    if not urls:
        inner = ('<div style="padding:22px">还没有收到订阅邮件，'
                 '明早 0 点那封到了自动显示。</div>')
    else:
        rows = []
        for u in urls:
            rows.append(
                '<div style="padding:10px 22px;display:flex;gap:10px;'
                'align-items:center;border-bottom:1px solid #e5eaf1">'
                '<code style="flex:1;word-break:break-all;'
                'font-size:13px">' + _esc(u) + '</code>'
                '<button onclick="navigator.clipboard.writeText(this.'
                'previousSibling.textContent);this.textContent='
                "'已复制'\" "
                'style="padding:6px 14px;border-radius:14px;'
                'border:1px solid #c8d2dd;background:#fff;'
                'cursor:pointer">复制</button></div>')
        inner = "".join(rows)
    return _page("🔗 节点订阅",
                 (data.get("date", "") + " " + data.get("time", "")),
                 "最新一期订阅链接，点复制粘到 Clash/v2ray。", inner)


def render_favs():
    with LOCK:
        manifest = load_manifest()
    favs = [e for e in manifest if e.get("fav")]
    favs.sort(key=lambda e: (e["date"], e["time"]), reverse=True)
    cats = _fav_cats(manifest)
    groups = {}
    for e in favs:
        groups.setdefault(e["fav"], []).append(e)
    bar = ('<div style="padding:12px 22px 2px;display:flex;gap:8px;'
           'align-items:center;flex-wrap:wrap">'
           '<input id="newcat" placeholder="新分类名，如：机器人主线" '
           'style="font-size:14px;padding:8px 14px;'
           'border:1.5px solid #c8d2dd;border-radius:18px;outline:none;'
           'width:230px">'
           '<button onclick="catNew()" style="font-size:14px;'
           'padding:8px 16px;border:none;border-radius:18px;'
           'background:#1f3a5f;color:#fff;font-weight:bold;'
           'cursor:pointer">＋ 新建分类</button>'
           '<span style="color:#7a8794;font-size:12.5px">分类可改名、'
           '可删除；删分类只取消收藏标记，不删文件</span></div>')
    js = ("<script>"
          "function catNew(){"
          "var v=document.getElementById('newcat').value.trim();"
          "if(!v){alert('先填分类名');return;}"
          "fetch('/fav/cat/new?name=' + encodeURIComponent(v))"
          ".then(function(r){return r.json()}).then(function(j){"
          "if(j.ok){location.reload();}"
          "else{alert(j.error||'新建失败');}});}"
          "function catRename(old){"
          "var v=prompt('把分类「' + old + '」改名为：', old);"
          "if(!v || v.trim()===old){return;}"
          "fetch('/fav/cat/rename?from=' + encodeURIComponent(old) + "
          "'&to=' + encodeURIComponent(v.trim()))"
          ".then(function(r){return r.json()}).then(function(j){"
          "if(j.ok){location.reload();}"
          "else{alert(j.error||'改名失败');}});}"
          "function catDel(name, n){"
          "if(!confirm('删除分类「' + name + '」？里面 ' + n + "
          "' 份的收藏标记会被取消（文件不删）。')){return;}"
          "fetch('/fav/cat/del?name=' + encodeURIComponent(name))"
          ".then(function(r){return r.json()}).then(function(j){"
          "if(j.ok){location.reload();}"
          "else{alert(j.error||'删除失败');}});}"
          "function hlJump(rel, hid){"
          "var q=[];"
          "if(/[?&]panel=1/.test(location.search))q.push('panel=1');"
          "if(/[?&]embed=1/.test(location.search))q.push('embed=1');"
          "location.href='/view?f=' + encodeURIComponent(rel) + "
          "(q.length ? '&' + q.join('&') : '') + '#hl-' + "
          "encodeURIComponent(hid);}"
          "</script>")
    hl_items = _hl_agg_items(manifest)
    hl_rows = "".join(
        f'<div class="row{" alt" if i % 2 else ""}" '
        f'data-rel="{_esc(it["rel"])}" data-hid="{_esc(it["hid"])}" '
        'onclick="hlJump(this.dataset.rel, this.dataset.hid)">'
        f'<span class="time">{_esc(it["date"][5:] or "—")}</span>'
        '<span class="subj"><span style="background:#fff3b0;'
        'border-radius:4px;padding:1px 5px;font-weight:500">'
        f'{_esc(it["q"][:110] + ("…" if len(it["q"]) > 110 else ""))}'
        '</span><span style="color:#7a8794;font-weight:400;'
        f'font-size:13px"> —— {_esc(it["subj"])}</span></span></div>'
        for i, it in enumerate(hl_items))
    hl_sec = (
        '<div class="datebar"><span class="d">🖍 划线</span>'
        f'<span class="cnt">共 {len(hl_items)} 条</span>'
        '<span style="margin-left:10px;font-size:12.5px;color:#7a8794">'
        '在报告、文章里划过的重点自动汇总到这里，点条目跳回原文划线处'
        '</span><div class="line"></div></div>'
        + (f'<div class="rows">{hl_rows}</div>' if hl_items else
           '<p style="padding:2px 22px 10px;color:#7a8794;'
           'font-size:13.5px">（还没有划线。在文档里选中文字点'
           '「🖍 划重点」，划过的段落就会出现在这里）</p>'))
    parts = [_searchbar_html(), bar, hl_sec]
    if not cats:
        parts.append('<p style="padding:4px 22px 18px">还没有分类。'
                     '先在上面新建一个，或在列表里点任意一行的'
                     '「☆ 收藏」把它归到一个分类里。</p>')
    for cat in cats:
        rows = groups.get(cat, [])
        parts.append(
            f'<div class="datebar"><span class="d">⭐ {_esc(cat)}</span>'
            f'<span class="cnt">共 {len(rows)} 份</span>'
            f'<span style="margin-left:10px;font-size:12.5px">'
            f'<a href="javascript:void(0)" data-cat="{_esc(cat)}" '
            f'onclick="catRename(this.dataset.cat)" '
            f'style="color:#33506e">改名</a> · '
            f'<a href="javascript:void(0)" data-cat="{_esc(cat)}" '
            f'data-n="{len(rows)}" '
            f'onclick="catDel(this.dataset.cat, this.dataset.n)" '
            f'style="color:#b91c1c">删除分类</a></span>'
            f'<div class="line"></div></div>')
        parts.append(_rows_html(rows) if rows else
                     '<p style="padding:2px 22px 10px;color:#7a8794;'
                     'font-size:13.5px">（空）</p>')
    parts.append(js)
    return _page("⭐ 收藏夹", f"共 {len(favs)} 份",
                 "收藏的报告和文章按分类放在这里。", "".join(parts))


def render_fav_chooser(rel, suffix):
    with LOCK:
        manifest = load_manifest()
    entry, cats = None, []
    for e in manifest:
        if rel in (e.get("full"), e.get("body")):
            entry = e
        if e.get("fav") and e["fav"] not in cats:
            cats.append(e["fav"])
    for c in _fav_cats():
        if c not in cats:
            cats.append(c)
    if entry is None:
        return _page("收藏", "", "没找到这份报告。",
                     '<p style="padding:4px 22px 18px">没找到这份报告。</p>')
    q = quote(rel, safe="")
    cur = entry.get("fav") or ""
    parts = [f'<div style="padding:16px 22px 4px;font-size:17px;'
             f'font-weight:bold">{_esc(entry["subject"])}</div>']
    if cur:
        parts.append(f'<p style="padding:2px 22px 0;color:#7a8794">'
                     f'现在收藏在「{_esc(cur)}」分类里。</p>')
    parts.append('<div style="padding:10px 22px 20px;display:flex;'
                 'flex-wrap:wrap;gap:10px;align-items:center">')
    for c in sorted(cats):
        if c == cur:
            continue
        parts.append(
            f'<a class="btn" style="font-size:15px;padding:9px 18px" '
            f'href="/fav/set?f={q}&cat={quote(c, safe="")}{suffix}">'
            f'⭐ {c}</a>')
    hid = ""
    if "panel=1" in suffix:
        hid += '<input type="hidden" name="panel" value="1">'
    if "embed=1" in suffix:
        hid += '<input type="hidden" name="embed" value="1">'
    parts.append(
        f'<form action="/fav/set" method="get" '
        f'style="display:flex;gap:8px;align-items:center;margin:0">'
        f'<input type="hidden" name="f" value="{_esc(rel)}">{hid}'
        f'<input name="cat" placeholder="新分类名，如：纪律线作者" '
        f'style="font-size:15px;padding:9px 14px;'
        f'border:1.5px solid #c8d2dd;border-radius:20px;outline:none">'
        f'<button type="submit" style="font-size:15px;padding:9px 18px;'
        f'border:none;border-radius:20px;background:#1f3a5f;'
        f'color:#fff;font-weight:bold;cursor:pointer">收藏</button>'
        f'</form>')
    if cur:
        parts.append(
            f'<a class="btn" style="font-size:15px;padding:9px 18px;'
            f'color:#b91c1c;border-color:#f0c6c6" '
            f'href="/fav/set?f={q}&cat={suffix}">取消收藏</a>')
    parts.append('</div>')
    return _page("收藏到分类", "", "点一个已有分类，或新建一个分类。",
                 "".join(parts))



# ---------------- 知识星球本地抓取（Mac 端） ----------------
ZSXQ_GROUPS = [("YOUR_PLANET_GROUP_ID_A", "投研星球A"),
               ("YOUR_PLANET_GROUP_ID_B", "投研星球B")]
_ZSXQ_STATE_PATH = os.path.join(APP_DIR, "zsxq_state.json")
_ZSXQ_UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
            "AppleWebKit/605.1.15 (KHTML, like Gecko) "
            "Version/14.1.2 Safari/605.1.15")


def _zsxq_state():
    try:
        with open(_ZSXQ_STATE_PATH, encoding="utf-8") as fh:
            st = json.load(fh)
        if isinstance(st, dict):
            return st
    except Exception:
        pass
    return {}


def _zsxq_save_state(st):
    try:
        with open(_ZSXQ_STATE_PATH, "w", encoding="utf-8") as fh:
            json.dump(st, fh, ensure_ascii=False)
    except Exception:
        pass


def _zsxq_api(path, token):
    req = urllib.request.Request(
        "https://api.zsxq.com" + path,
        headers={"User-Agent": _ZSXQ_UA,
                 "Referer": "https://wx.zsxq.com/",
                 "Origin": "https://wx.zsxq.com",
                 "Cookie": f"zsxq_access_token={token}",
                 "Authorization": token,
                 "Accept": "application/json"})
    with _open_direct(req, timeout=20) as r:
        return json.loads(r.read().decode("utf-8", "replace"))


def _zsxq_parse_time(s):
    for fmt in ("%Y-%m-%dT%H:%M:%S.%f%z", "%Y-%m-%dT%H:%M:%S%z",
                "%Y-%m-%dT%H:%M:%S.%f", "%Y-%m-%dT%H:%M:%S"):
        try:
            dt = datetime.strptime(str(s), fmt)
            if dt.tzinfo is not None:
                dt = dt.astimezone(LOCAL_TZ).replace(tzinfo=None)
            return dt
        except Exception:
            continue
    return datetime.now(LOCAL_TZ)


def _zsxq_plain(text):
    """星球文本里的 <e .../> 标记（话题/提及/链接）还原成纯文本。"""
    def _sub(m):
        attrs = dict(re.findall(r'(\w+)="([^"]*)"', m.group(0)))
        t = urllib.parse.unquote(attrs.get("title", ""))
        return ("@" + t) if attrs.get("type") == "mention" else t
    return re.sub(r'<e\s+[^>]*?/?>', _sub, text or "")


_STOCK_NAMES = None
_STOCK_RE = None
_NAME_STOP = {"机器人", "新产业"}


def _stock_name_re():
    global _STOCK_NAMES, _STOCK_RE
    if _STOCK_RE is not None:
        return _STOCK_RE
    try:
        with open(os.path.join(APP_DIR, "stock_names.json"),
                  encoding="utf-8") as fh:
            _STOCK_NAMES = {k: v for k, v in json.load(fh).items()
                            if k not in _NAME_STOP and len(k) >= 2}
    except Exception:
        _STOCK_NAMES = {}
    if _STOCK_NAMES:
        names = sorted(_STOCK_NAMES, key=len, reverse=True)
        _STOCK_RE = re.compile("|".join(re.escape(n) for n in names))
    else:
        _STOCK_RE = False
    return _STOCK_RE


def _zsxq_linkify(text):
    """正文里的股票名挂经典版跳转链接（与邮件同一套口径）。"""
    rx = _stock_name_re()
    if not rx:
        return _esc(text)
    out, pos = [], 0
    for m in rx.finditer(text):
        out.append(_esc(text[pos:m.start()]))
        out.append(
            f'<a href="hammerspoon://emjump?code={_STOCK_NAMES[m.group(0)]}" '
            f'style="color:#2563eb;text-decoration:none;'
            f'font-weight:600">{_esc(m.group(0))}</a>')
        pos = m.end()
    out.append(_esc(text[pos:]))
    return "".join(out)


def _zsxq_rich(text):
    """星球文本转 HTML：<e .../> 标记渲染成色标/链接，其余转义分段。"""
    out = ['<style>'
           '.article .ztag{background:#e3ecfd;color:#2456a6;'
           'border-radius:6px;padding:0 5px;font-weight:600}'
           '.article .zmen{color:#2456a6;font-weight:600}'
           '</style>']
    for line in (text or "").split("\n"):
        buf, pos = "", 0
        for m in re.finditer(r'<e\s+[^>]*?/?>', line):
            buf += _zsxq_linkify(line[pos:m.start()])
            attrs = dict(re.findall(r'(\w+)="([^"]*)"', m.group(0)))
            typ = attrs.get("type", "")
            title = urllib.parse.unquote(attrs.get("title", ""))
            if typ == "hashtag":
                buf += f'<span class="ztag">{_esc(title)}</span>'
            elif typ == "mention":
                buf += f'<span class="zmen">@{_esc(title)}</span>'
            elif typ == "link":
                href = urllib.parse.unquote(attrs.get("href", ""))
                buf += (f'<a href="{_esc(href)}" target="_blank">'
                        f'{_esc(title or href)}</a>')
            elif title:
                buf += _esc(title)
            pos = m.end()
        buf += _zsxq_linkify(line[pos:])
        if buf.strip():
            out.append(f"<p>{buf}</p>")
    return "".join(out)


def _zsxq_topic_text(t):
    if t.get("type") == "q&a":
        q = ((t.get("question") or {}).get("text") or "").strip()
        a = ((t.get("answer") or {}).get("text") or "").strip()
        parts = []
        if q:
            parts.append("【问】" + q)
        if a:
            parts.append("【答】" + a)
        return "\n".join(parts)
    talk = t.get("talk") or {}
    return (talk.get("text") or t.get("text") or "").strip()


def _zsxq_topic_images(t):
    out = []
    for holder in (t.get("talk") or {}, t.get("question") or {},
                   t.get("answer") or {}):
        for im in holder.get("images") or []:
            u = ((im.get("original") or {}).get("url")
                 or (im.get("large") or {}).get("url") or "")
            if u and u not in out:
                out.append(u)
    return out


def _zsxq_topic_files(t):
    return (t.get("talk") or {}).get("files") or []


def _zsxq_download_file(token, fmeta, date_s):
    fid = fmeta.get("file_id")
    name = str(fmeta.get("name") or f"file-{fid}")
    if not fid:
        return None
    try:
        j = _zsxq_api(f"/v2/files/{fid}/download_url", token)
        rd = j.get("resp_data") or {}
        url = rd.get("download_url") if isinstance(rd, dict) else str(rd)
        if not url:
            return None
        req = urllib.request.Request(url, headers={"User-Agent": _ZSXQ_UA})
        with _open_direct(req, timeout=60) as r:
            data = r.read()
        ddir = os.path.join(reports_root(), date_s, "zsxqfiles")
        os.makedirs(ddir, exist_ok=True)
        safe = sanitize(name) or f"file-{fid}"
        path = os.path.join(ddir, safe)
        n = 1
        while os.path.exists(path):
            n += 1
            base, ext = os.path.splitext(safe)
            path = os.path.join(ddir, f"{base}-{n}{ext}")
        with open(path, "wb") as fh:
            fh.write(data)
        return f"{date_s}/zsxqfiles/{os.path.basename(path)}"
    except Exception:
        return None


def _zsxq_post_page(title, frag):
    t = _esc(title)
    return f"""<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{t}</title><style>
body {{ margin:0; background:#c9d8e8; color:#1c2733;
  font-family:-apple-system,"PingFang SC","Microsoft YaHei",sans-serif; }}
.wrap {{ max-width:1080px; margin:0; padding:18px 20px 40px;
  background:#dce6f1; min-height:100vh; }}
.article {{ font-size:16.5px; line-height:1.85; word-break:break-word; }}
.article img {{ max-width:100%; height:auto; }}
.article table {{ border-collapse:collapse; max-width:100%; }}
.article td, .article th {{ border:1px solid #dfe4ea; padding:5px 8px; }}
.article a {{ color:#2563eb; }}
.article h1 {{ font-size:20px; }} .article h2 {{ font-size:18px; }}
.article h3 {{ font-size:16.5px; }}
</style></head><body><div class="wrap">
<div class="article">{frag}</div>
</div></body></html>"""


def _zsxq_summary_raw(raw):
    """预览简要：取前约 420 字（按行累积），截断返回 (文本, 是否截断)。"""
    out, total = [], 0
    for ln in (raw or "").split("\n"):
        plain = _zsxq_plain(ln).strip()
        if not plain:
            continue
        if total + len(plain) > 420 and out:
            return "\n".join(out), True
        if not out and len(plain) > 600:
            return _zsxq_plain(ln)[:420], True
        out.append(ln)
        total += len(plain)
        if total >= 420:
            return "\n".join(out), True
    return raw, False


def _zsxq_title_truncated(api, first):
    """接口 title 是否被截短：以省略号结尾，或是正文首行的前缀。"""
    if api.rstrip().endswith(("...", "…")):
        return True
    return bool(first) and first.startswith(api) and len(first) > len(api)


def _zsxq_pick_title(api_title, text):
    """帖子标题：接口 title 常被服务端截成约 15 字＋「...」，不能直接
    用；被截短时改用正文首行（放宽到 120 字，列表行再由 CSS 省略到
    按钮前）。接口 title 是完整独立标题（不是首行前缀）时仍尊重它。"""
    first = next((ln.strip() for ln in (text or "").splitlines()
                  if ln.strip()), "")
    api = (api_title or "").strip()
    if api and not _zsxq_title_truncated(api, first):
        return api
    return first[:120] or api or "（无标题）"


_ZSXQ_TFIX_DONE = [False]


def _zsxq_first_line_of_stored(rel):
    """已存帖子全文 HTML → 正文第一行纯文本（回填被截短的标题用，
    只读本地文件、不必再调接口）。"""
    try:
        with open(os.path.join(reports_root(), rel),
                  encoding="utf-8") as fh:
            doc = fh.read()
    except Exception:
        return ""
    import html as _html
    doc = re.sub(r"<style.*?</style>", " ", doc, flags=re.S)
    m = re.search(r'<div class="article">(.*)</div>\s*</body>', doc,
                  re.S)
    body = m.group(1) if m else doc
    body = re.sub(r"</p\s*>", "\n", body)
    body = re.sub(r"<[^>]+>", "", body)
    for ln in _html.unescape(body).splitlines():
        if ln.strip():
            return ln.strip()
    return ""


def _zsxq_fix_titles_once():
    """旧帖标题回填（每进程一次）：清单里标题被接口截短（以省略号
    结尾、或不长于 16 字且短于正文首行）的星球条目，从本地存的全文
    HTML 取首行重算 subject；新帖由 _zsxq_pick_title 直接存长标题。"""
    if _ZSXQ_TFIX_DONE[0]:
        return
    _ZSXQ_TFIX_DONE[0] = True
    try:
        with LOCK:
            mlist = load_manifest()
            changed = False
            for e in mlist:
                if e.get("src") != "zsxq":
                    continue
                gname = dict(ZSXQ_GROUPS).get(e.get("gid") or "",
                                               e.get("author") or "")
                subj = e.get("subject") or ""
                tp = subj
                if gname and subj.startswith(gname + " · "):
                    tp = subj[len(gname) + 3:]
                if not _zsxq_title_truncated(tp, "") and len(tp) > 16:
                    continue
                first = _zsxq_first_line_of_stored(e.get("full") or "")
                if not first:
                    continue
                newt = _zsxq_pick_title(tp, first)
                if newt and newt != tp:
                    e["subject"] = (f"{gname} · {newt}" if gname
                                     else newt)
                    changed = True
            if changed:
                save_manifest(mlist)
                log("星球旧帖标题已按正文首行回填")
    except Exception:
        pass


def _zsxq_file_text_preview(rel, cap=4000):
    """附件转文本预览（投研页展示用）：DOCX 用 zip+xml，PDF 用
    Spotlight mdls 抽文本；抽不出返回空串。只预览不落盘。"""
    full = os.path.join(reports_root(), rel or "")
    low = (rel or "").lower()
    try:
        if low.endswith(".docx"):
            import zipfile
            with zipfile.ZipFile(full) as zf:
                xml = zf.read("word/document.xml").decode(
                    "utf-8", "ignore")
            xml = re.sub(r"</w:p>", "\n", xml)
            text = re.sub(r"<[^>]+>", "", xml)
        elif low.endswith(".pdf"):
            out = subprocess.run(
                ["mdls", "-raw", "-name", "kMDItemTextContent", full],
                capture_output=True, text=True, timeout=20)
            text = out.stdout or ""
            if text.strip() in ("(null)", ""):
                return ""
        else:
            return ""
    except Exception:
        return ""
    text = re.sub(r"\n{3,}", "\n\n", _html.unescape(text)).strip()
    return text[:cap]


def _zsxq_store_topic(gid, gname, token, t, enqueue=True):
    tid = str(t.get("topic_id") or "")
    dt = _zsxq_parse_time(t.get("create_time") or "")
    date_s, time_s = f"{dt:%Y-%m-%d}", f"{dt:%H:%M}"
    raw = _zsxq_topic_text(t)
    text = _zsxq_plain(raw)
    title = _zsxq_pick_title(t.get("title"), text)
    owner = ((t.get("owner") or {}).get("name") or "").strip()
    paras = _zsxq_rich(raw)
    for u in _zsxq_topic_images(t):
        paras += f'<p><img src="{_esc(u)}"></p>'
    hasfile = False
    downloaded = {}
    for fm in _zsxq_topic_files(t):
        rel = _zsxq_download_file(token, fm, date_s)
        if rel:
            downloaded[str(fm.get("name") or "附件")] = rel
        nm = _esc(str(fm.get("name") or "附件"))
        sz = fm.get("size") or 0
        szs = f"（{sz / 1048576:.1f} MB）" if sz else ""
        if rel:
            hasfile = True
            feed = ("已投喂逻辑线" if str(fm.get("name") or "")
                    .lower().endswith((".pdf", ".docx"))
                    else "未投喂（非 PDF/DOCX）")
            paras += (f'<p>📎 <a href="/files/{_esc(rel)}">{nm}</a>'
                      f"{szs} · {feed}</p>")
            preview = _zsxq_file_text_preview(rel)
            if preview:
                paras += (
                    '<details style="margin:6px 0 14px">'
                    '<summary style="cursor:pointer;color:#2563eb">'
                    "附件转文本预览（投喂逻辑线的内容）</summary>"
                    '<pre style="white-space:pre-wrap;word-break:'
                    'break-all;background:#f8fafc;border:1px solid '
                    '#e2e8f0;border-radius:8px;padding:12px;'
                    'font-size:14px;line-height:1.7">'
                    f"{_esc(preview)}</pre></details>")
            elif str(fm.get("name") or "").lower().endswith(
                    (".pdf", ".docx")):
                paras += ('<p style="color:#8494a7;font-size:14px">'
                          "附件文本本机预览抽取失败，服务端仍会"
                          "抽取投喂。</p>")
        else:
            paras += f"<p>📎 {nm}{szs}（下载失败，可回星球看）</p>"
    day_dir = os.path.join(reports_root(), date_s)
    os.makedirs(day_dir, exist_ok=True)
    stem = f"zsxq-{gid[-4:]}-{tid}"
    rel = f"{date_s}/{stem}.html"
    frag = _localize_images(paras, f"https://wx.zsxq.com/group/{gid}",
                            date_s, stem)
    page = _zsxq_post_page(f"{gname} · {title}", frag)
    with open(os.path.join(reports_root(), rel), "w",
              encoding="utf-8") as fh:
        fh.write(page)
    body_rel = rel
    sraw, truncated = _zsxq_summary_raw(raw)
    if truncated:
        sfrag = _zsxq_rich(sraw) + (
            '<p style="color:#8494a7;font-size:14px">……</p>')
        sfrag = _localize_images(sfrag,
                                 f"https://wx.zsxq.com/group/{gid}",
                                 date_s, stem + "-s")
        body_rel = f"{date_s}/{stem}-s.html"
        with open(os.path.join(reports_root(), body_rel), "w",
                  encoding="utf-8") as fh:
            fh.write(_zsxq_post_page(f"{gname} · {title}", sfrag))
    entry = {"id": f"zsxq-{gid}-{tid}", "date": date_s, "time": time_s,
             "subject": f"{gname} · {title}", "full": rel, "body": body_rel,
             "read": False, "author": gname,
             "pubtime": f"{date_s} {time_s}", "src": "zsxq", "gid": gid,
             "hasfile": hasfile, "fmt": 5}
    if enqueue:
        # v105：新帖纯文本入邮件桥队列；入队失败不影响存帖主流程。
        try:
            files = [{"name": str(fm.get("name") or "附件"),
                      "size": int(fm.get("size") or 0),
                      "path": downloaded.get(
                          str(fm.get("name") or "附件"), "")}
                     for fm in _zsxq_topic_files(t)]
            _zsxq_push_enqueue({
                "id": tid, "gid": gid, "group": gname,
                "date": date_s, "time": time_s, "title": title,
                "text": text, "hasfile": bool(files), "files": files})
        except Exception as exc:
            log(f"星球推送入队失败 {tid}：{exc}")
    return entry


# ---- v105：星球帖子邮件桥推送（逻辑线用） -------------------------
# 新抓帖子纯文本先入队（reports 根 zsxq_push_queue.jsonl），推送扫描
# 整批打包一个 jsonl 附件、用本机 163 SMTP 推给 Muse（复用文章推送桥
# 发送方式与收件地址）；SMTP 成功才清队列，失败保留、同一批最多每
# 10 分钟重试一次。状态存 reports 根 zsxq_push_state.json。上线首轮
# 把今天已抓到的帖子补推一次（backfill_date 防重复），更早存量不补。
# 图片不同步；v109 起 PDF/DOCX 附件本体随信投喂·投研页显示投喂状态·今日附件补推与转文本预览逻辑线#（单份≤12MB、整批≤20MB），服务端抽文本进包。
# config 开关 zsxq_push_enabled（默认开），收件可 zsxq_push_to 覆盖。
_ZSXQ_PUSH_LOCK = threading.Lock()
_ZSXQ_PUSH_QLOCK = threading.Lock()
_ZSXQ_BACKFILL_DONE = [False]


def _zsxq_push_queue_path():
    return os.path.join(reports_root(), "zsxq_push_queue.jsonl")


def _zsxq_push_state_path():
    return os.path.join(reports_root(), "zsxq_push_state.json")


def _zsxq_push_enabled():
    return bool(CFG.get("zsxq_push_enabled", True))


def _zsxq_push_to():
    return CFG.get("zsxq_push_to") or DISCIPLINE_PUSH_TO


def _zsxq_interval_sec(now, settings_min):
    """星球拉取间隔：工作日 08:30–15:30 每 10 分钟，其余按设置。"""
    mins = now.hour * 60 + now.minute
    if now.weekday() < 5 and 8 * 60 + 30 <= mins < 15 * 60 + 30:
        return 600
    return max(1, int(settings_min or 30)) * 60


def _zsxq_push_load_state():
    st = load_json(_zsxq_push_state_path(), {})
    return st if isinstance(st, dict) else {}


def _zsxq_push_read_queue():
    items = []
    try:
        with open(_zsxq_push_queue_path(), encoding="utf-8") as fh:
            for ln in fh:
                ln = ln.strip()
                if not ln:
                    continue
                try:
                    it = json.loads(ln)
                except Exception:
                    continue
                if isinstance(it, dict) and it.get("id"):
                    items.append(it)
    except OSError:
        pass
    return items


def _zsxq_push_enqueue(item, force=False):
    """一条帖子入队；已在队列或已推送过的 id 不重复入队。"""
    tid = str(item.get("id") or "")
    if not tid:
        return False
    with _ZSXQ_PUSH_QLOCK:
        sent = set(_zsxq_push_load_state().get("sent_ids") or [])
        if tid in sent and not force:
            return False
        if any(str(x.get("id")) == tid
               for x in _zsxq_push_read_queue()):
            return False
        os.makedirs(reports_root(), exist_ok=True)
        with open(_zsxq_push_queue_path(), "a", encoding="utf-8") as fh:
            fh.write(json.dumps(item, ensure_ascii=False) + "\n")
    return True


def _zsxq_text_of_stored(rel):
    """已落盘帖子 HTML → 正文纯文本（补推用，只读本地文件）。"""
    try:
        with open(os.path.join(reports_root(), rel),
                  encoding="utf-8", errors="replace") as fh:
            doc = fh.read()
    except Exception:
        return "", []
    import html as _html
    files = []
    for nm, sz in re.findall(
            r"📎\s*(?:<a[^>]*>)?([^<（]+)(?:</a>)?"
            r"(?:（([\d.]+)\s*MB）)?", doc):
        nm = _html.unescape(nm).strip()
        if nm:
            files.append({
                "name": nm,
                "size": int(float(sz) * 1048576) if sz else 0})
    doc = re.sub(r"<style.*?</style>", " ", doc, flags=re.S)
    m = re.search(r'<div class="article">(.*)</div>\s*</body>', doc,
                  re.S)
    body = m.group(1) if m else doc
    body = re.sub(r"</p\s*>", "\n", body)
    body = re.sub(r"<br\s*/?>", "\n", body)
    body = re.sub(r"<[^>]+>", "", body)
    lines = [ln.strip() for ln in _html.unescape(body).splitlines()]
    for href, nm in re.findall(
            r'href="/files/([^"]+)"[^>]*>([^<]+)</a>', doc):
        for f in files:
            if f.get("name") == _html.unescape(nm).strip() \
                    and not f.get("path"):
                f["path"] = _html.unescape(href)
    return "\n".join(ln for ln in lines if ln), files


def _zsxq_push_backfill_today(state):
    """上线首轮一次性补推：今天已抓到的帖子入队，之后不再补。
    返回入队条数；已补过（backfill_date 有值）直接返回 0。"""
    if _ZSXQ_BACKFILL_DONE[0] or state.get("backfill_date"):
        _ZSXQ_BACKFILL_DONE[0] = True
        return 0
    today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
    with LOCK:
        mlist = list(load_manifest())
    n = 0
    for e in mlist:
        if e.get("src") != "zsxq" or e.get("date") != today:
            continue
        gid = e.get("gid") or ""
        gname = dict(ZSXQ_GROUPS).get(gid, e.get("author") or "")
        subj = e.get("subject") or ""
        title = subj[len(gname) + 3:] if gname and \
            subj.startswith(gname + " · ") else subj
        text, files = _zsxq_text_of_stored(e.get("full") or "")
        item = {
            "id": str(e.get("id") or "").rsplit("-", 1)[-1],
            "gid": gid, "group": gname, "date": e.get("date") or today,
            "time": e.get("time") or "", "title": title, "text": text,
            "hasfile": bool(e.get("hasfile") or files), "files": files}
        try:
            if _zsxq_push_enqueue(item):
                n += 1
        except Exception as exc:
            log(f"星球补推入队失败 {item['id']}：{exc}")
    state["backfill_date"] = today
    _ZSXQ_BACKFILL_DONE[0] = True
    save_json(_zsxq_push_state_path(), state)
    if n:
        log(f"星球邮件桥今日补推入队 {n} 条")
    return n


def _zsxq_push_backfill_files_today(state):
    """v111 一次性补推：今天带附件的帖子重新入队，让附件本体
    投喂逻辑线（v110 之前推过的只有文件名）。按日期防重复。"""
    today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
    if state.get("files_backfill_date") == today:
        return 0
    with LOCK:
        mlist = list(load_manifest())
    n = 0
    for e in mlist:
        if e.get("src") != "zsxq" or e.get("date") != today \
                or not e.get("hasfile"):
            continue
        gid = e.get("gid") or ""
        gname = dict(ZSXQ_GROUPS).get(gid, e.get("author") or "")
        text, files = _zsxq_text_of_stored(e.get("full") or "")
        item = {
            "id": str(e.get("id") or "").rsplit("-", 1)[-1],
            "gid": gid, "group": gname, "date": today,
            "time": e.get("time") or "", "title": "文件补推",
            "text": text, "hasfile": True, "files": files}
        try:
            if _zsxq_push_enqueue(item, force=True):
                n += 1
        except Exception as exc:
            log(f"星球附件补推入队失败 {item['id']}：{exc}")
    state["files_backfill_date"] = today
    save_json(_zsxq_push_state_path(), state)
    if n:
        log(f"星球附件补推入队 {n} 条")
    return n


def _zsxq_push_build_message(items, now):
    """整批组装一封推送邮件，返回 (EmailMessage, 附件文件名)。"""
    fname = f"zsxq-{now:%Y%m%d-%H%M}.jsonl"
    payload = "\n".join(
        json.dumps(it, ensure_ascii=False) for it in items) + "\n"
    msg = EmailMessage()
    msg["From"] = CFG.get("email", "")
    msg["To"] = _zsxq_push_to()
    msg["Subject"] = (f"【星球推送】{now:%Y-%m-%d %H:%M} "
                      f"新增{len(items)}条")
    pending, total = [], 0
    for it in items:
        for f in (it.get("files") or []):
            nm = str(f.get("name") or "")
            rel = str(f.get("path") or "")
            if not rel or not nm.lower().endswith((".pdf", ".docx")):
                continue
            full = os.path.join(reports_root(), rel)
            try:
                size = os.path.getsize(full)
            except OSError:
                continue
            if size > 12 * 1048576 or total + size > 20 * 1048576:
                continue
            with open(full, "rb") as fh:
                pending.append((nm, fh.read()))
            total += size
    msg.set_content(
        f"星球投研新增 {len(items)} 条，纯文本见附件 jsonl"
        "（每行一条）。图片未同步；PDF/DOCX 附件本体随信投喂·投研页显示投喂状态·今日附件补推与转文本预览"
        f"逻辑线（本批 {len(pending)} 份），只作产业知识线索。")
    for nm, data in pending:
        msg.add_attachment(
            data, maintype="application",
            subtype="pdf" if nm.lower().endswith(".pdf")
            else "vnd.openxmlformats-officedocument"
                 ".wordprocessingml.document",
            filename=nm)
    msg.add_attachment(payload.encode("utf-8"), maintype="text",
                       subtype="plain", filename=fname)
    return msg, fname


def _zsxq_push_deliver(msg, fname):
    """发送一封：DRY 模式只把 .eml 落盘捕获、不连网；否则走 163
    SMTP_SSL（凭据复用 config 的 email/auth_code，同文章推送桥）。"""
    if os.environ.get("ZSXQ_PUSH_SMTP_DRY") == "1":
        d = os.environ.get("ZSXQ_PUSH_DRY_DIR") or os.path.join(
            reports_root(), "zsxq_push_dry")
        os.makedirs(d, exist_ok=True)
        stamp = datetime.now(LOCAL_TZ).strftime("%H%M%S")
        with open(os.path.join(d, fname[:-6] + f"-{stamp}.eml"),
                  "wb") as fh:
            fh.write(msg.as_bytes())
        return
    with smtplib.SMTP_SSL("smtp.163.com", 465, timeout=30) as srv:
        srv.login(CFG.get("email", ""), CFG.get("auth_code", ""))
        srv.send_message(msg)


def _zsxq_push_scan():
    """推送扫描：补推检查＋队列整批发送。成功清已发条目（保留发送
    期间新入队的），失败保留队列且 10 分钟内不重试同一批。"""
    if not _ZSXQ_PUSH_LOCK.acquire(blocking=False):
        return
    try:
        if not _zsxq_push_enabled():
            return
        state = _zsxq_push_load_state()
        _zsxq_push_backfill_today(state)
        _zsxq_push_backfill_files_today(state)
        items = _zsxq_push_read_queue()
        if not items:
            return
        now_ts = time.time()
        if now_ts - float(state.get("last_fail_ts") or 0) < 600:
            return
        now = datetime.now(LOCAL_TZ)
        state["last_try"] = now.strftime("%Y-%m-%d %H:%M:%S")
        try:
            msg, fname = _zsxq_push_build_message(items, now)
            _zsxq_push_deliver(msg, fname)
        except Exception as exc:
            state["last_fail_ts"] = now_ts
            state["last_error"] = f"{type(exc).__name__}: {exc}"
            save_json(_zsxq_push_state_path(), state)
            log(f"星球推送失败（队列保留 {len(items)} 条）：{exc}")
            return
        sent_ids = [str(it.get("id")) for it in items]
        with _ZSXQ_PUSH_QLOCK:
            remain = [x for x in _zsxq_push_read_queue()
                      if str(x.get("id")) not in set(sent_ids)]
            qpath = _zsxq_push_queue_path()
            if remain:
                with open(qpath, "w", encoding="utf-8") as fh:
                    for x in remain:
                        fh.write(json.dumps(x, ensure_ascii=False)
                                 + "\n")
            else:
                try:
                    os.remove(qpath)
                except OSError:
                    pass
        state["last_sent"] = now.strftime("%Y-%m-%d %H:%M:%S")
        state["total_sent"] = int(state.get("total_sent") or 0) \
            + len(items)
        state["sent_ids"] = (
            list(state.get("sent_ids") or []) + sent_ids)[-5000:]
        state.pop("last_fail_ts", None)
        state.pop("last_error", None)
        save_json(_zsxq_push_state_path(), state)
        log(f"星球推送已发送 {len(items)} 条")
    except Exception as exc:
        log(f"星球推送扫描异常：{exc}")
    finally:
        _ZSXQ_PUSH_LOCK.release()


def zsxq_push_kick():
    """后台线程触发一次推送扫描（启动时＋每次拉取后＋轮询每轮）。"""
    try:
        threading.Thread(target=_zsxq_push_scan, daemon=True).start()
    except Exception:
        pass


def _zsxq_push_status_text():
    """星球页状态行小字：已推送累计／上次推送／待推送。"""
    try:
        if not _zsxq_push_enabled():
            return "邮件推送已关闭"
        state = _zsxq_push_load_state()
        pending = len(_zsxq_push_read_queue())
        total = int(state.get("total_sent") or 0)
        last = (state.get("last_sent") or "")[11:16]
        parts = [f"邮件推送累计 {total} 条"]
        if last:
            parts.append(f"上次推送 {last}")
        if pending:
            parts.append(f"待推送 {pending} 条")
        return " · ".join(parts)
    except Exception:
        return ""


def _chrome_zsxq_token():
    """v104aq（2026-12-16 用户定自动获取）：从本机 Chrome 读
    知识星球令牌——先 Cookie 库 zsxq_access_token（同东财
    解密法），再扫 Local Storage。读不到返回空串。"""
    try:
        import hashlib as _hl
        db = os.path.expanduser(
            "~/Library/Application Support/Google/Chrome/Default/Cookies")
        if os.path.isfile(db):
            key_b64 = subprocess.run(
                ["security", "find-generic-password", "-w",
                 "-s", "Chrome Safe Storage"],
                capture_output=True, text=True, timeout=60).stdout.strip()
            if key_b64:
                key = _hl.pbkdf2_hmac("sha1", key_b64.encode(),
                                      b"saltysalt", 1003, dklen=16)
                tmp = tempfile.mktemp(suffix=".db")
                shutil.copy(db, tmp)
                try:
                    con = sqlite3.connect(tmp)
                    rows = con.execute(
                        "SELECT encrypted_value FROM cookies WHERE "
                        "host_key LIKE '%zsxq.com' AND "
                        "name='zsxq_access_token'").fetchall()
                    con.close()
                finally:
                    os.unlink(tmp)
                for (enc,) in rows:
                    if enc and enc[:3] == b"v10":
                        p = subprocess.run(
                            ["openssl", "enc", "-d", "-aes-128-cbc",
                             "-K", key.hex(), "-iv", (b" " * 16).hex()],
                            input=enc[3:], capture_output=True, timeout=10)
                        val = p.stdout
                        if len(val) > 32:
                            try:
                                val[32:].decode()
                                val = val[32:]
                            except UnicodeDecodeError:
                                pass
                        tok = val.decode("utf-8", "replace").strip()
                        if tok:
                            return tok
    except Exception:
        pass
    try:
        base = os.path.expanduser(
            "~/Library/Application Support/Google/Chrome/Default/"
            "Local Storage/leveldb")
        for fn_ in sorted(os.listdir(base), reverse=True):
            if not fn_.endswith((".log", ".ldb")):
                continue
            data = open(os.path.join(base, fn_), "rb").read()
            idx = data.rfind(b"zsxq_access_token")
            if idx < 0:
                continue
            seg = data[idx:idx + 600]
            m = re.findall(rb"[A-Za-z0-9_\-]{20,}", seg)
            for cand in m:
                t = cand.decode()
                if t != "zsxq_access_token":
                    return t
    except Exception:
        pass
    return ""


def _zsxq_token_auto(s):
    tok = (s.get("zsxq_token") or "").strip()
    auto = _chrome_zsxq_token()
    if auto and auto != tok:
        s["zsxq_token"] = auto
        _save_settings(s)
        return auto
    return tok or auto


def _zsxq_pull(gid):
    """拉一个星球的新帖：只存本地 HTML＋登记清单。返回新增数。"""
    s = _load_settings()
    token = _zsxq_token_auto(s)
    if not token:
        raise RuntimeError("还没填星球令牌（设置页）")
    gname = dict(ZSXQ_GROUPS).get(gid, gid)
    st = _zsxq_state()
    gst = st.setdefault(gid, {})
    seen = set(gst.get("seen") or [])
    bootstrap = not seen
    cutoff = (datetime.now(LOCAL_TZ)
              - timedelta(days=1)).strftime("%Y-%m-%d")
    fresh = []
    end_time = ""
    for _ in range(6):
        path = (f"/v2/groups/{gid}/topics?scope=all&count=30"
                + (f"&end_time={quote(end_time, safe='')}"
                   if end_time else ""))
        j = _zsxq_api(path, token)
        if not j.get("succeeded"):
            raise RuntimeError(
                f"星球接口拒绝：{j.get('error') or j.get('code') or '未知'}")
        topics = ((j.get("resp_data") or {}).get("topics")) or []
        if not topics:
            break
        stop = False
        for t in topics:
            tid = str(t.get("topic_id") or "")
            if tid in seen:
                stop = True
                break
            seen.add(tid)
            dt = _zsxq_parse_time(t.get("create_time") or "")
            if bootstrap and f"{dt:%Y-%m-%d}" < cutoff:
                continue
            fresh.append(t)
        if stop or len(topics) < 30:
            break
        end_time = str(topics[-1].get("create_time") or "")
        if not end_time:
            break
    new_entries = []
    for t in reversed(fresh):
        try:
            new_entries.append(_zsxq_store_topic(gid, gname, token, t))
        except Exception:
            continue
    if new_entries:
        with LOCK:
            mlist = load_manifest()
            have = {e.get("id") for e in mlist}
            mlist.extend(e for e in new_entries if e["id"] not in have)
            save_manifest(mlist)
    gst["seen"] = sorted(seen)[-3000:]
    gst["last_fetch"] = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d %H:%M:%S")
    gst["last_new"] = len(new_entries)
    gst["last_error"] = ""
    gst["fail_streak"] = 0
    gst.pop("retry_at", None)
    st[gid] = gst
    _zsxq_save_state(st)
    _tok_mark("zsxq", True)
    zsxq_push_kick()
    return len(new_entries)


_ZSXQ_RETRY_DELAYS = (120, 300)  # 临时拒绝自动重试间隔（秒）：第1次失败2分钟后、第2次5分钟后


def _zsxq_note_failure(gid, e):
    """只把一次拉取失败记进状态机（不发起拉取）：临时拒绝先记待重试，
    连续 3 次失败才按「令牌可能失效」标记并弹每日一次通知。单次失败
    绝不直接判令牌失效。"""
    st = _zsxq_state()
    gst = st.setdefault(gid, {})
    now = datetime.now(LOCAL_TZ)
    streak = int(gst.get("fail_streak") or 0) + 1
    gst["fail_streak"] = streak
    raw = f"{type(e).__name__}: {e}"
    if streak <= len(_ZSXQ_RETRY_DELAYS):
        delay = _ZSXQ_RETRY_DELAYS[streak - 1]
        gst["retry_at"] = (now + timedelta(seconds=delay)).strftime(
            "%Y-%m-%d %H:%M:%S")
        gst["last_error"] = (
            f"接口临时拒绝，约 {delay // 60} 分钟后自动重试"
            f"（第 {streak} 次失败：{raw}）")
    else:
        gst.pop("retry_at", None)
        gst["last_error"] = (
            f"连续 {streak} 次拉取失败，令牌可能已失效，"
            f"请到设置页重新粘贴（最近失败：{raw}）")
    st[gid] = gst
    _zsxq_save_state(st)
    log(f"星球拉取失败 {gid}（连续第 {streak} 次）：{e}")
    if streak > len(_ZSXQ_RETRY_DELAYS):
        _tok_mark("zsxq", False, "星球连续拉取失败", auth=True)


def _zsxq_pull_safe(gid):
    """失败先按临时故障处理：短间隔自动重试，连续 3 次都失败才按
    「令牌可能失效」提示并弹每日一次通知。星球接口对脚本式请求偶有
    临时拒绝/会话冷，旧版一有拒绝就报令牌过期属误报（2026-11-09 修）。"""
    try:
        return _zsxq_pull(gid)
    except Exception as e:
        _zsxq_note_failure(gid, e)
        return 0


def _zsxq_pull_retry(gid, tries=3):
    """手动拉取专用：星球接口对冷/首回请求偶发临时拒绝（返回
    succeeded=false、error=内部错误），在同一次请求内短间隔重试
    几次再判失败；全失败抛最后一次异常，由调用方统一记一次账，
    不按尝试次数重复记账。「还没填令牌」这类确定性错误不重试。"""
    last = None
    for i in range(tries):
        try:
            return _zsxq_pull(gid)
        except Exception as e:
            last = e
            if "还没填星球令牌" in str(e):
                raise
            if i < tries - 1:
                time.sleep(4 if i == 0 else 10)
    raise last


def _zsxq_migrate_some(limit=30):
    """已下载的旧帖（无 fmt 标记）逐条按话题详情重渲染成新格式。"""
    s = _load_settings()
    token = (s.get("zsxq_token") or "").strip()
    if not token:
        return 0
    with LOCK:
        mlist = load_manifest()
    todo = [e for e in mlist
            if e.get("src") == "zsxq" and e.get("fmt") != 5][:limit]
    done = 0
    for e in todo:
        tid = str(e["id"]).rsplit("-", 1)[-1]
        gid = e.get("gid") or ""
        try:
            j = _zsxq_api(f"/v2/topics/{tid}", token)
            t = (j.get("resp_data") or {})
            if isinstance(t, dict) and isinstance(t.get("topic"), dict):
                t = t["topic"]
            if not isinstance(t, dict) or not t.get("topic_id"):
                continue
            _zsxq_store_topic(gid, dict(ZSXQ_GROUPS).get(gid, ""),
                              token, t, enqueue=False)
            with LOCK:
                ml = load_manifest()
                for x in ml:
                    if x.get("id") == e["id"]:
                        x["fmt"] = 5
                save_manifest(ml)
            done += 1
        except Exception:
            continue
    return done


def zsxq_loop():
    while True:
        try:
            s = _load_settings()
            if s.get("zsxq_enabled", True) and \
                    (s.get("zsxq_token") or "").strip():
                _zsxq_migrate_some(30)
                st = _zsxq_state()
                now = datetime.now(LOCAL_TZ)
                interval = _zsxq_interval_sec(
                    now, int(s.get("zsxq_interval_min", 30) or 30))
                for gid, _n in ZSXQ_GROUPS:
                    gst = st.get(gid) or {}
                    due = True
                    ra = gst.get("retry_at")
                    if ra:
                        try:
                            due = now >= datetime.strptime(
                                ra, "%Y-%m-%d %H:%M:%S").replace(
                                tzinfo=LOCAL_TZ)
                        except Exception:
                            due = True
                    elif gst.get("last_fetch"):
                        try:
                            lf = datetime.strptime(
                                gst["last_fetch"],
                                "%Y-%m-%d %H:%M:%S").replace(
                                tzinfo=LOCAL_TZ)
                            due = (now - lf).total_seconds() >= interval
                        except Exception:
                            due = True
                    if due:
                        _zsxq_pull_safe(gid)
                # v105：每轮顺带触发推送扫描（失败重试靠它，扫描内有
                # 10 分钟限频与空队列早退，不会刷屏发信）。
                zsxq_push_kick()
        except Exception as e:
            log(f"星球轮询出错：{e}")
        time.sleep(20)


def render_zsxq(gid=None):
    s = _load_settings()
    if not s.get("zsxq_enabled", True):
        return _page("模块已关闭", "", "",
                     '<p style="padding:18px 22px">'
                     "星球模块已在设置页关闭。</p>")
    _zsxq_fix_titles_once()
    st = _zsxq_state()
    with LOCK:
        mlist = load_manifest()
    entries = [e for e in mlist if e.get("src") == "zsxq"]
    entries.sort(key=lambda e: (e["date"], e["time"]), reverse=True)
    token_ok = bool((s.get("zsxq_token") or "").strip())
    chips = {ZSXQ_GROUPS[0][0]: ("题材库", "#dbeafe", "#1e40af"),
             ZSXQ_GROUPS[1][0]: ("星球B", "#ede9fe", "#5b21b6")}
    parts = ["<style>"
             ".ztabs{display:flex;gap:8px;padding:12px 22px 2px;"
             "flex-wrap:wrap}"
             ".ztab{font-size:14px;padding:6px 16px;"
             "border:1.5px solid #c8d2dd;border-radius:18px;"
             "background:#fff;cursor:pointer;color:#33506e}"
             ".ztab.on{background:#1f3a5f;color:#fff;"
             "border-color:#1f3a5f;font-weight:bold}"
             ".zrow{display:flex;gap:10px;align-items:baseline;"
             "padding:8px 22px;border-bottom:1px solid #eef1f5}"
             ".zchip{font-size:11.5px;border-radius:10px;"
             "padding:1px 8px;white-space:nowrap;font-weight:700}"
             ".zstar{display:inline-block;padding:3px 12px;"
             "border:1.5px solid #b9c9da;border-radius:14px;"
             "background:#fff;color:#33506e;font-size:12.5px;"
             "text-decoration:none;white-space:nowrap}"
             ".zstar:hover{background:#eef4fb}"
             ".zstard{background:#fdf3d7;border-color:#dfba55;"
             "color:#7c5f10}"
             ".zhisthead{margin:16px 22px 2px;padding:10px 14px;"
             "background:#eef2f7;border:1px solid #dde5ee;"
             "border-radius:10px;font-weight:800;font-size:14.5px;"
             "color:#33506e;cursor:pointer}"
             ".zhisthead .zharr{float:right;color:#7a8794}"
             "</style>"]
    status = []
    if not token_ok:
        status.append("还没填星球令牌：到 ⚙ 设置页「知识星球」卡里粘贴一次，"
                      "之后自动抓取。")
    for g, n in ZSXQ_GROUPS:
        gst = st.get(g) or {}
        if gst.get("last_fetch"):
            status.append(f"{n} 最近拉取 {gst['last_fetch']} · 新增 "
                          f"{gst.get('last_new', 0)} 条")
        if gst.get("last_error"):
            status.append(f"{n} 上次出错：{gst['last_error']}")
    _push_st = _zsxq_push_status_text()
    if _push_st:
        status.append(_push_st)
    if status:
        parts.append(
            '<div style="padding:10px 22px 0;color:#5b6b7f;'
            'font-size:13.5px">'
            + " · ".join(_esc(x) for x in status) + "</div>")
    tabs = [("all", "全部"), (ZSXQ_GROUPS[0][0], ZSXQ_GROUPS[0][1]),
            (ZSXQ_GROUPS[1][0], ZSXQ_GROUPS[1][1])]
    init = gid if gid in dict(ZSXQ_GROUPS) else "all"
    parts.append('<div class="ztabs">' + "".join(
        f'<button class="ztab{" on" if k == init else ""}" '
        f'onclick="zFilter(\'{k}\', this)">{n}</button>'
        for k, n in tabs)
        + '<button onclick="zsxqRefresh(this)" '
        'style="margin-left:auto;font-size:13.5px;padding:6px 14px;'
        'border:1.5px solid #c8d2dd;border-radius:18px;background:#fff;'
        'cursor:pointer;color:#33506e">↻ 拉取新帖</button>'
        '<span id="zfetchhint" style="display:none;margin-left:10px;'
        'color:#b3402e;font-size:13px"></span></div>')
    if not entries:
        parts.append('<p style="padding:14px 22px">还没有抓到帖子。'
                     "填好令牌后点「立即拉取新帖」，或等自动轮询。</p>")
    today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
    yday = (datetime.now(LOCAL_TZ)
            - timedelta(days=1)).strftime("%Y-%m-%d")
    # v88：最近两天（今天＋昨天，按帖子日期）照常展开；更早的日期组
    # 全部收进一个「历史」区，默认折叠，点标题行才展开。分组筛选仍是
    # 逐行显隐、口径不变（zHist 展开时会同步组显隐）。
    recent = {today, yday}
    old_total = sum(1 for e in entries if e["date"] not in recent)
    cur = None
    hist_open = False
    for e in entries:
        if e["date"] != cur:
            if cur is not None:
                parts.append("</div>")
            cur = e["date"]
            if cur not in recent and not hist_open:
                hist_open = True
                parts.append(
                    '<div class="zhisthead" onclick="zHist(this)">'
                    f'🗂 历史 · 更早 {old_total} 条'
                    '<span class="zharr">▸</span></div>'
                    '<div id="zhist" style="display:none">')
            lab = ("今天" if cur == today else
                   "昨天" if cur == yday else cur)
            parts.append(
                f'<div class="zgroup"><div style="padding:16px 22px 4px;'
                f'font-weight:800;font-size:15px">{lab} · {cur}</div>')
        cn, cb, cc = chips.get(e.get("gid") or "",
                               ("星球", "#eef2f7", "#33506e"))
        fav = e.get("fav")
        qf = quote(e["full"], safe="")
        if fav:
            star = (f'<a class="zstar zstard" href="javascript:void(0)" '
                    f'onclick="favOpen(\'{qf}\')">⭐ {_esc(fav)}</a>')
        else:
            star = (f'<a class="zstar" href="javascript:void(0)" '
                    f'onclick="favOpen(\'{qf}\')">☆ 收藏</a>')
        clip = " 📎" if e.get("hasfile") else ""
        # v89：源文件按钮（与报告列表同口径——fetch /reveal 在访达里
        # 定位本地存档文件，不真导航；reveal() 与 toast 由 _page
        # 公共脚本提供，本页直接调用）
        zfname = e["full"].rsplit("/", 1)[-1]
        srcbtn = (f'<a class="zstar" href="javascript:void(0)" '
                  f'onclick="event.stopPropagation();'
                  f'reveal(\'{e["full"]}\',\'{zfname}\')">源文件</a>')
        subj = e["subject"]
        gname = dict(ZSXQ_GROUPS).get(e.get("gid") or "", "")
        if gname and subj.startswith(gname + " · "):
            subj = subj[len(gname) + 3:]
        parts.append(
            f'<div class="zrow" data-gid="{e.get("gid") or ""}" '
            f'data-prev="/view?f={quote(e.get("body") or e["full"], safe="")}&panel=1&embed=1&bare=1" '
            f'data-full="/view?f={quote(e["full"], safe="")}&panel=1&embed=1" '
            f'data-subj="{_esc(subj)}">'
            f'<span style="color:#7a8794;font-size:12.5px;flex:none">'
            f'{e["time"]}</span>'
            f'<span class="zchip" style="background:{cb};color:{cc};'
            f'flex:none">'
            f"{cn}</span>"
            f'<span style="flex:1;min-width:0;white-space:nowrap;'
            f'overflow:hidden;text-overflow:ellipsis;'
            f'font-size:14.5px;cursor:pointer" '
            f'title="{_esc(subj)}" onclick="zOpen(this)">'
            f'{_esc(subj)}{clip}</span>'
            f'<span style="font-size:13px;white-space:nowrap;flex:none">'
            f'{srcbtn} {star} '
            f'<a class="zstar" href="javascript:void(0)" '
            f'onclick="zFull(this)">HTML</a></span></div>')
    if cur is not None:
        parts.append("</div>")
    if hist_open:
        parts.append("</div>")
    parts.append(
        '<div id="zmask" style="display:none;position:fixed;inset:0;'
        'background:rgba(20,35,55,.45);z-index:200" '
        'onclick="if(event.target===this)zClose()">'
        '<div style="max-width:880px;margin:5vh auto 0;background:#fff;'
        'border-radius:14px;overflow:hidden;'
        'box-shadow:0 12px 40px rgba(0,0,0,.3);display:flex;'
        'flex-direction:column;max-height:88vh">'
        '<div style="display:flex;align-items:center;gap:10px;'
        'padding:12px 16px;border-bottom:1px solid #e5ebf1">'
        '<span id="zpt" style="flex:1;font-size:15px;font-weight:700;'
        'color:#1f3a5f"></span>'
        '<a id="zpf" class="zstar" href="javascript:void(0)" '
        'onclick="zFull()">原文HTML</a>'
        '<button onclick="zClose()" style="font-size:15px;'
        'padding:4px 12px;border:1.5px solid #c8d2dd;border-radius:14px;'
        'background:#fff;cursor:pointer">✕</button></div>'
        '<iframe id="zpframe" style="border:0;width:100%;height:66vh;'
        'background:#dce6f1"></iframe>'
        "</div></div>")
    parts.append(
        "<script>"
        "function zFilter(f, btn){"
        "document.querySelectorAll('.ztab').forEach(function(b){"
        "b.classList.toggle('on', b === btn);});"
        "document.querySelectorAll('.zrow').forEach(function(r){"
        "var show = (f === 'all' || "
        "r.getAttribute('data-gid') === f);"
        "r.style.display = show ? '' : 'none';});"
        "document.querySelectorAll('.zgroup').forEach(function(g){"
        "var any = false;"
        "g.querySelectorAll('.zrow').forEach(function(r){"
        "if (r.style.display !== 'none') any = true;});"
        "g.style.display = any ? '' : 'none';});}"
        "function favOpen(f){"
        "var u = '/fav?f=' + f;"
        "if (/[?&]embed=1/.test(location.search)) {"
        "parent.postMessage({museTab: u, museTitle: '⭐ 收藏'}, '*');"
        "} else { location.href = u; }}"
        "function zHint(e){var h=document.getElementById('zfetchhint');"
        "if(!h)return;"
        "h.textContent=(e&&e.indexOf('令牌')>=0)?e:"
        "'接口临时拒绝，稍后自动重试';"
        "h.style.display='inline';}"
        "function zsxqRefresh(b){b.disabled=true;"
        "b.textContent='拉取中…';"
        "fetch('/zsxq/fetch?g=all')"
        ".then(function(r){return r.json()})"
        ".then(function(j){"
        "if(j.ok){location.reload();}"
        "else{b.disabled=false;b.textContent='↻ 拉取新帖';"
        "zHint(j.error||'');}"
        "},function(){b.disabled=false;"
        "b.textContent='↻ 拉取新帖';zHint('');});}"
        "function zOpen(el){"
        "var r = el.closest('.zrow'); if (!r) return;"
        "document.getElementById('zpt').textContent = "
        "r.getAttribute('data-subj') || '';"
        "window.ZFULL = r.getAttribute('data-full');"
        "document.getElementById('zpframe').src = "
        "r.getAttribute('data-prev');"
        "document.getElementById('zmask').style.display = 'block';}"
        "function zFull(el){"
        "var u = window.ZFULL;"
        "if (el) { var r = el.closest('.zrow');"
        "if (r) u = r.getAttribute('data-full'); }"
        "if (!u) return;"
        "if (/[?&]embed=1/.test(location.search)) {"
        "parent.postMessage({museTab: u, museTitle: '📄 原文HTML'}, '*');"
        "} else { window.open(u); }}"
        "function zClose(){"
        "document.getElementById('zmask').style.display = 'none';"
        "document.getElementById('zpframe').src = 'about:blank';}"
        "document.addEventListener('keydown', function(ev){"
        "if (ev.key === 'Escape') zClose();});"
        "</script>")
    parts.append(
        "<script>"
        "function zHist(el){"
        "var h = document.getElementById('zhist'); if (!h) return;"
        "var show = h.style.display === 'none';"
        "h.style.display = show ? '' : 'none';"
        "var a = el.querySelector('.zharr');"
        "if (a) a.textContent = show ? '▾' : '▸';"
        "if (show) {"
        "h.querySelectorAll('.zgroup').forEach(function(g){"
        "var any = false;"
        "g.querySelectorAll('.zrow').forEach(function(r){"
        "if (r.style.display !== 'none') any = true;});"
        "g.style.display = any ? '' : 'none';});}}"
        "</script>")
    return _page("🪐 星球投研", "", "两个星球本地抓取存档（只存本机）",
                 "".join(parts))


# ---------------- 开盘啦实时数据 ----------------
_KPL_UA = ("Dalvik/2.1.0 (Linux; U; Android 9; SHARK PRS-A0 "
           "Build/PQ3A.190605.01141736)")
_KPL_CACHE = {"ts": 0, "data": None}
_KPL_SEED_PATH = os.path.join(APP_DIR, "kpl_cache.json")


def _kpl_save_seed(data):
    # 上次成功数据落盘：程序重开时先用它秒开页面，页面轮询随即刷成最新
    try:
        with open(_KPL_SEED_PATH, "w", encoding="utf-8") as fh:
            json.dump(data, fh, ensure_ascii=False)
    except Exception:
        pass


def _kpl_seed():
    try:
        with open(_KPL_SEED_PATH, encoding="utf-8") as fh:
            d = json.load(fh)
        if isinstance(d, dict) and (d.get("info") or d.get("plates")):
            return d
    except Exception:
        pass
    return None

_KPL_CSS = """
.kplwrap { max-width:1600px; margin:0 auto; }
.kplgrid { display:grid; grid-template-columns:5fr 7fr; gap:18px;
  margin-top:18px; }
@media (max-width: 900px) { .kplgrid { grid-template-columns:1fr; } }
.kcard { background:rgba(9,17,33,.60); border:1px solid rgba(255,255,255,.22);
  border-radius:18px; padding:18px 20px; color:#e8eef7; }
.khead { display:flex; align-items:baseline; gap:10px; font-size:19px;
  font-weight:bold; margin-bottom:12px; }
.kday { margin-left:auto; font-size:13px; color:#a9bcd4; font-weight:normal; }
.bignum { display:flex; gap:34px; font-size:16.5px; margin-bottom:6px; }
.bignum b { font-size:25px; }
.knote { color:#93a7bf; font-size:13px; margin-left:4px; }
.bks { display:flex; align-items:flex-end; gap:5px; padding-top:10px; }
.bk { flex:1; text-align:center; min-width:0; }
.bkn { font-size:13px; color:#fff; margin-bottom:4px; }
.bkbar { width:78%; margin:0 auto; border-radius:3px 3px 0 0; }
.bkl { font-size:12px; color:#a9bcd4; margin-top:5px; white-space:nowrap; }
.split { display:flex; height:12px; border-radius:6px; overflow:hidden;
  margin-top:16px; background:#2f9e5f; }
.split .sup { background:#d64545; height:100%; }
.splitlab { display:flex; justify-content:space-between; font-size:14.5px;
  margin-top:6px; }
.up { color:#ff7a72; } .dn { color:#5fc98a; }
.vol { margin-top:14px; border-top:1px solid rgba(255,255,255,.14);
  padding-top:12px; font-size:15.5px; }
.volrow { padding:3px 0; }
.voltag { display:inline-block; border-radius:5px; color:#fff;
  font-size:12.5px; padding:1px 7px; margin-right:8px; }
.voltag.a { background:#7a8794; } .voltag.b { background:#e07b39; }
.ptab { width:100%; border-collapse:collapse; font-size:15.5px; }
.ptab th { text-align:left; color:#a9bcd4; font-weight:normal;
  font-size:13.5px; padding:6px 8px;
  border-bottom:1px solid rgba(255,255,255,.18); white-space:nowrap; }
.ptab td { padding:8px; border-bottom:1px solid rgba(255,255,255,.08);
  white-space:nowrap; }
.ptab .qd { font-weight:bold; font-size:17px; }
.pname { font-weight:bold; }
.pcode { color:#8fa5bd; font-size:12.5px; }
.kplgrid2 { display:grid; grid-template-columns:5fr 3fr 4fr; gap:18px;
  margin-top:18px; align-items:start; }
.kplgrid3 { display:grid; grid-template-columns:5fr 7fr; gap:18px;
  margin-top:18px; align-items:start; }
@media (max-width: 900px) { .kplgrid2, .kplgrid3 { grid-template-columns:1fr; } }
.ptab td.qd { text-align:right; }
.ptab tr.sep td { text-align:center; color:#8fa5bd; font-size:12.5px;
  padding:5px 8px; }
.ptab tr.prow { cursor:pointer; }
.ptab tr.prow:hover td { background:rgba(120,170,255,.13); }
.moodclk { cursor:pointer; }
.bignum .moodclk:hover { text-decoration:underline; }
.bk.moodclk:hover .bkbar { filter:brightness(1.3); }
#moodmask { position:fixed; inset:0; background:rgba(4,10,20,.62);
  z-index:2001; display:none; align-items:flex-start;
  justify-content:center; overflow:auto; padding:26px 10px; }
#moodpop { background:#0e1a2e; border:1px solid #33507c;
  border-radius:14px; max-width:900px; width:100%;
  padding:14px 18px 18px; color:#e8eef7;
  box-shadow:0 18px 50px rgba(0,0,0,.5); }
table.pstock td.tg { font-size:12.5px; color:#c9d8ee; }
#mp-pager { text-align:center; margin-top:12px; }
.mpg { background:#1b2c47; color:#cfe0f5; border:1px solid #33507c;
  border-radius:8px; padding:5px 14px; cursor:pointer;
  font-size:13.5px; }
.mpg:hover { background:#27406a; }
.mpginfo { margin:0 12px; color:#9db4d4; font-size:13px; }
#platemask { position:fixed; inset:0; background:rgba(4,10,20,.62);
  z-index:2000; display:none; align-items:flex-start;
  justify-content:center; overflow:auto; padding:26px 10px; }
#platepop { background:#0e1a2e; border:1px solid #33507c;
  border-radius:14px; max-width:880px; width:100%;
  padding:14px 18px 18px; color:#e8eef7;
  box-shadow:0 18px 50px rgba(0,0,0,.5); }
.pp-head { display:flex; justify-content:space-between;
  align-items:center; font-size:17px; font-weight:700;
  margin-bottom:8px; }
.pp-x { cursor:pointer; opacity:.75; padding:2px 8px; }
.pp-x:hover { opacity:1; }
.pp-grid { display:grid; grid-template-columns:1fr 1fr; gap:14px; }
@media (max-width:760px) { .pp-grid { grid-template-columns:1fr; } }
.pp-ttl { font-weight:700; margin:4px 0 6px; }
table.pstock { width:100%; border-collapse:collapse; font-size:13.5px; }
table.pstock td, table.pstock th { padding:5px 6px;
  border-bottom:1px solid rgba(140,170,220,.14); text-align:left; }
table.pstock td.n, table.pstock th.n { text-align:right;
  font-variant-numeric:tabular-nums; }
table.pstock td.up { color:#ff7a6b; font-weight:700; }
table.pstock td.dn { color:#5fd68a; font-weight:700; }
.pstk { color:#9fc2ff; cursor:pointer; font-weight:bold; }
.pstk:hover { text-decoration:underline; }
.lbtag { background:#7a2d20; color:#ffd9d0; border-radius:4px;
  font-size:11px; padding:0 4px; margin-left:4px; }
a.stk { color:#eef3f9; text-decoration:none; font-weight:bold; }
a.stk:hover { color:#ffb86b; }
.pills { display:inline-flex; gap:6px; }
.spill { cursor:pointer; font-size:12px; font-weight:bold; padding:3px 12px;
  white-space:nowrap;
  border-radius:999px; background:rgba(255,255,255,.08); color:#aeb9cc;
  border:1px solid rgba(255,255,255,.14); }
.spill.on { background:#2f6fb4; color:#fff; border-color:#2f6fb4; }
.fptabs { display:inline-flex; gap:6px; }
.ftab { cursor:pointer; font-size:13px; font-weight:bold; padding:4px 14px;
  white-space:nowrap;
  border-radius:999px; background:rgba(255,255,255,.08); color:#aeb9cc;
  border:1px solid rgba(255,255,255,.14); }
.ftab.on { background:#b4532a; color:#fff; border-color:#b4532a; }
.fpane { max-height:600px; overflow-y:auto; padding-right:2px; }
.subpills { margin:10px 0 4px; display:flex; gap:6px; }
.subhead { font-size:13.5px; font-weight:bold; color:#ffd9a0; margin:12px 0 4px; }
.tlitem { display:flex; gap:10px; padding:9px 2px;
  border-bottom:1px solid rgba(255,255,255,.08); }
.tltime { color:#ffb86b; font-weight:bold; font-size:13px; min-width:40px; }
.tlmain { flex:1; min-width:0; }
.tlrow { font-size:13.5px; line-height:1.5; }
.tldetail { color:#aeb9cc; font-size:12.5px; line-height:1.55; margin-top:2px; }
.tlplate { color:#8fd0ff; font-size:12px; white-space:nowrap; padding-top:2px; }
.tag { display:inline-block; font-size:11px; font-weight:bold; padding:1px 8px;
  border-radius:999px; margin-right:6px; }
.tag.up { background:rgba(224,49,49,.2); color:#ff9d9d; }
.tag.dn { background:rgba(30,160,90,.2); color:#7fe0ae; }
.tag.mid { background:rgba(90,140,220,.2); color:#a9c8ff; }
.zbfeed { max-height:600px; overflow-y:auto; padding-right:2px; }
.zbitem { display:flex; gap:10px; padding:9px 2px;
  border-bottom:1px solid rgba(255,255,255,.08); }
.zbtime { color:#ffb86b; font-weight:bold; font-size:13px; min-width:40px; }
.zbtext { font-size:13.5px; line-height:1.65; color:#e8edf5; }
.zbchips { margin-top:5px; display:flex; flex-wrap:wrap; gap:5px; }
.zbchip { font-size:12px; background:rgba(255,255,255,.07);
  border:1px solid rgba(255,255,255,.1); border-radius:8px; padding:2px 8px; }
.ghead { font-size:13.5px; font-weight:bold; color:#ffd9a0; margin:10px 0 2px; }
.zttable { width:100%; border-collapse:collapse; font-size:13.5px; }
.zttable td { padding:6px 4px; border-bottom:1px solid rgba(255,255,255,.08);
  vertical-align:top; }
.zttable .r { text-align:right; white-space:nowrap; }
.zttable .mut { color:#8fa5bd; font-size:12px; }
.zyreason { color:#aeb9cc; font-size:12.5px; line-height:1.55; }
.lhbline { font-size:13px; line-height:1.95; }
.lhbline .amt { color:#ffb86b; font-weight:bold; }
.capnote { color:#8fa5bd; font-size:12px; margin:6px 0 2px; }
.ztscroll { max-height:560px; overflow-y:auto; padding-right:2px; }
.lstack { display:flex; flex-direction:column; gap:18px; min-width:0; }
.idxbig { display:flex; gap:12px; align-items:baseline; margin:2px 0 6px; }
.idxbig b { font-size:26px; }
.idxbig span { font-size:15px; font-weight:bold; }
::-webkit-scrollbar { width:9px; height:9px; }
::-webkit-scrollbar-track { background:transparent; }
::-webkit-scrollbar-thumb { background:rgba(150,170,200,.30);
  border-radius:99px; }
::-webkit-scrollbar-thumb:hover { background:rgba(170,195,225,.5); }
.kplgrid2, .kplgrid3 { align-items:stretch; }
.kcard { display:flex; flex-direction:column; }
.lstack > .kcard:last-child { flex:1; }
.ztscroll { flex:1 1 auto; min-height:200px; max-height:686px;
  overflow-y:auto; }
.zbfeed { flex:1 1 auto; min-height:200px; max-height:600px;
  overflow-y:auto; }
.fpane { flex:1 1 auto; min-height:200px; max-height:600px;
  overflow-y:auto; }
.kplrefresh { background:#2f6fb4; color:#fff; border:none; padding:6px 16px;
  border-radius:999px; font-size:13px; font-weight:bold; cursor:pointer;
  white-space:nowrap; }
.kplrefresh:disabled { opacity:.55; cursor:default; }
.kplsw { color:#cfe0f2; font-size:13px; display:flex; align-items:center;
  gap:5px; white-space:nowrap; }
.kplsel { background:#12233d; color:#dbe4f0; border:1px solid #33507a;
  border-radius:8px; padding:5px 8px; font-size:13px; }
.secnav { display:flex; gap:8px; flex-wrap:wrap; margin:14px 2px 0; }
.secnav a { display:inline-block; background:rgba(255,255,255,.13);
  border:1px solid rgba(255,255,255,.32); border-radius:999px;
  padding:6px 14px; color:#e8eefc; font-weight:600; font-size:13.5px;
  text-decoration:none; }
.secnav a:hover { background:rgba(255,255,255,.24); }
.secnav a.on { background:#2f6fb3; border-color:#2f6fb3; color:#fff; }
.ttstep { margin:10px 0 4px; border:1px solid rgba(255,255,255,.09);
  border-radius:12px; padding:8px 10px; background:rgba(255,255,255,.03); }
.ttstep .shead { display:flex; align-items:center; gap:8px; margin-bottom:7px; }
.tierbadge { min-width:30px; height:30px; border-radius:9px;
  display:inline-flex; align-items:center; justify-content:center;
  font-size:16px; font-weight:800; color:#fff; padding:0 4px; }
.tier1 { background:#5b7a99; } .tier2 { background:#b8862a; }
.tier3 { background:#c25e2a; } .tier4 { background:#c23a2a; }
.tier5 { background:#a61e1e; }
.stkrow { display:flex; flex-wrap:wrap; gap:6px; }
.stkchip { background:rgba(255,255,255,.06);
  border:1px solid rgba(255,255,255,.11); border-radius:9px;
  padding:4px 9px; font-size:13px; }
.stkchip .tm { color:#ffb86b; font-size:12px; margin-right:5px; }
.stkchip .pl { color:#8fd0ff; font-size:12px; margin-left:5px; }
.stkchip .lb { color:#ff9d9d; font-size:12px; margin-left:5px; }
.zycard { border:1px solid rgba(255,255,255,.09);
  border-left:3px solid #b4532a; border-radius:10px; padding:8px 10px;
  margin:10px 0; background:rgba(255,255,255,.03); }
.zycard .zhead { display:flex; gap:8px; align-items:center;
  margin-bottom:3px; }
.zycard .zname { font-size:14.5px; font-weight:800; }
.zycard .zcnt { background:rgba(224,49,49,.2); color:#ff9d9d;
  font-size:11.5px; font-weight:700; border-radius:99px; padding:1px 8px; }
.zyrow { padding:5px 0; border-top:1px dashed rgba(255,255,255,.08); }
.concept { background:rgba(143,208,255,.13); color:#8fd0ff;
  border-radius:6px; padding:0 6px; font-size:11.5px; margin-left:4px; }
.lhbgrid { display:grid; grid-template-columns:1fr 1fr; gap:10px; }
.lhbcol { border:1px solid rgba(255,255,255,.09); border-radius:10px;
  padding:8px 10px; background:rgba(255,255,255,.03); }
.lhbrow { display:flex; justify-content:space-between; font-size:13px;
  padding:2px 0; }
.lhbrow .amt { color:#ffb86b; font-weight:700; }
.wwgrid { display:grid; gap:10px;
  grid-template-columns:repeat(auto-fit, minmax(105px, 1fr)); }
@media (max-width: 900px) { .wwgrid { grid-template-columns:repeat(2, 1fr); } }
.wwtile { background:rgba(255,255,255,.04);
  border:1px solid rgba(255,255,255,.09); border-radius:11px;
  padding:9px 10px; }
.wwname { font-size:13px; font-weight:700; color:#dbe4f0; }
.wwprice { font-size:19px; font-weight:800; margin-top:3px; }
.wwchg { font-size:13px; font-weight:700; }
.wwsub { color:#8fa5bd; font-size:11.5px; line-height:1.55; margin-top:4px; }
.zygrid { display:grid; grid-template-columns:1fr 1fr; gap:10px;
  align-items:start; }
@media (max-width: 900px) { .zygrid { grid-template-columns:1fr; } }
.zygrid .zycard { margin:0; }
.ttgroup { margin:10px 0 4px; }
.ttdate { font-size:13.5px; color:#ffb86b; margin:0 0 6px; }
.ttdate b { font-size:15px; }
.ttstale { color:#ff7b72; font-weight:700; margin-left:8px; }
.tttab { width:100%; border-collapse:collapse; }
.tttab td { padding:4px 6px; font-size:13.5px;
  border-top:1px solid rgba(255,255,255,.06); }
.tttab .tttime { color:#ffb86b; width:52px; white-space:nowrap; }
.tttab .ttname { font-weight:700; white-space:nowrap; }
.tttab .ttlab { color:#ff9d9d; white-space:nowrap; }
.tttab .ttpl { color:#8fd0ff; text-align:right; }
"""

_KPL_JS = """
var KPL_IDS = {mood: 'moodcard', plate: 'plate-top',
  plateall: 'plate-all', idx: 'idx-sh',
  idxcy: 'idx-cy', idxkc: 'idx-kc', kospi: 'idx-kp',
  yidong: 'yidongwrap',
  ww: 'futureswrap', zt: 'ztwrap',
  dt: 'dtwrap', zb: 'zbwrap', ld: 'sub-ld', hc: 'sub-hc', tt: 'ttwrap',
  lhb: 'lhbwrap', zy: 'zywrap'};
function kplPoll(fresh) {
  return fetch(fresh ? '/kpl.json?fresh=1' : '/kpl.json')
    .then(function(r) { return r.json(); })
    .then(function(j) {
      for (var k in KPL_IDS) {
        var el = document.getElementById(KPL_IDS[k]);
        if (el && j[k]) el.innerHTML = j[k];
      }
      var dl = document.getElementById('kpldate');
      if (dl && j.t) {
        var n = new Date(),
          p = function(x) { return (x < 10 ? '0' : '') + x; };
        dl.textContent = n.getFullYear() + '-' + p(n.getMonth() + 1) + '-' +
          p(n.getDate()) + ' · 更新 ' + j.t;
      }
    }, function() {});
}
function kplTradingNow() {
  var d = new Date(), wd = d.getDay();
  if (wd === 0 || wd === 6) return false;
  var m = d.getHours() * 60 + d.getMinutes();
  // 只在交易时段自动刷新：09:15–11:35、12:55–15:05（两头各留几分钟
  // 收定格数据）；非交易时间数据已定格，不再空刷（用户 2026-11-08 定）
  return (m >= 555 && m <= 695) || (m >= 775 && m <= 905);
}
var kplTimer = null;
function kplStopTimer() {
  if (kplTimer) { clearInterval(kplTimer); kplTimer = null; }
}
function kplSecVal() {
  var el = document.getElementById('kplsec');
  var v = el ? parseFloat(String(el.value).replace(/[^0-9.]/g, '')) : NaN;
  if (!v || v < 15) v = 15;
  if (v > 1800) v = 1800;
  return Math.round(v);
}
function kplStartTimer() {
  kplStopTimer();
  var cb = document.getElementById('kplauto');
  if (cb && cb.checked) {
    kplTimer = setInterval(function() {
      if (kplTradingNow()) kplPoll(false);
    }, kplSecVal() * 1000);
  }
}
function kplAutoSet(cb) {
  fetch('/settings/set?kpl_auto=' + (cb.checked ? '1' : '0'))
    .then(function() {
      kplStartTimer();
      if (window.showToast) {
        showToast(cb.checked ? '开盘啦自动更新已开' : '开盘啦自动更新已关');
      }
    });
}
function kplSecSet(el) {
  var v = kplSecVal();
  el.value = v;
  fetch('/settings/set?kpl_sec=' + v).then(function() {
    kplStartTimer();
    if (window.showToast) showToast('开盘啦刷新频率：' + v + ' 秒');
  });
}
kplStartTimer();
// 打开页面先强制回源刷一次：晚间打开时首屏可能来自下午定格的内存
// 缓存/磁盘种子，而复盘啦（天梯等）是盘后才发布的，不回源就会整块
// 停在上一期（2026-11-09 晚天梯停在 11-06 实测定位）
kplPoll(true);
var kplFastTimer = null, kplFastBusy = false;
function kplFastSecVal() {
  var el = document.getElementById('kplfastsec');
  var v = el ? parseFloat(String(el.value).replace(/[^0-9.]/g, '')) : NaN;
  if (!v || v < 3) v = 3;
  if (v > 300) v = 300;
  return Math.round(v);
}
function kplFastPoll() {
  if (kplFastBusy || !kplTradingNow()) return;
  kplFastBusy = true;
  fetch('/kpl-live.json').then(function(r) { return r.json(); })
    .then(function(j) {
      kplFastBusy = false;
      if (!j || j.error) return;
      ['mood', 'idx', 'idxcy', 'idxkc', 'kospi'].forEach(function(k) {
        var el = document.getElementById(KPL_IDS[k]);
        if (el && j[k]) el.innerHTML = j[k];
      });
      var dl = document.getElementById('kpldate');
      if (dl && j.t) {
        var n = new Date(),
          p = function(x) { return (x < 10 ? '0' : '') + x; };
        dl.textContent = n.getFullYear() + '-' + p(n.getMonth() + 1) +
          '-' + p(n.getDate()) + ' · 更新 ' + j.t;
      }
    }, function() { kplFastBusy = false; });
}
function kplFastStart() {
  if (kplFastTimer) { clearInterval(kplFastTimer); kplFastTimer = null; }
  var cb = document.getElementById('kplfast');
  if (cb && cb.checked) {
    kplFastTimer = setInterval(kplFastPoll, kplFastSecVal() * 1000);
  }
}
function kplFastSet(cb) {
  fetch('/settings/set?kpl_fast=' + (cb.checked ? '1' : '0'))
    .then(function() {
      kplFastStart();
      if (window.showToast) {
        showToast(cb.checked ? '重点快刷已开（人气＋指数）'
                             : '重点快刷已关');
      }
    });
}
function kplFastSecSet(el) {
  var v = kplFastSecVal();
  el.value = v;
  fetch('/settings/set?kpl_fast_sec=' + v).then(function() {
    kplFastStart();
    if (window.showToast) showToast('重点快刷间隔：' + v + ' 秒');
  });
}
kplFastStart();
function closePlate() {
  document.getElementById('platemask').style.display = 'none';
}
function emQuoteUrl(c) { c = String(c);
  var p = c.indexOf('920') === 0 ? 'bj' : /^[69]/.test(c) ? 'sh'
        : /^[48]/.test(c) ? 'bj' : 'sz';
  return 'https://quote.eastmoney.com/' + p + c + '.html'; }
function jumpStock(c) {
  if (/Android|iPhone|iPad|iPod/i.test(navigator.userAgent)) {
    location.href = emQuoteUrl(c); return; }
  fetch('/jump?code=' + c); }
function ppEsc(s) {
  return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}
function openPlate(code, name) {
  var mask = document.getElementById('platemask');
  document.getElementById('pp-title').textContent =
    name + ' · 领涨领跌';
  var body = document.getElementById('pp-body');
  body.innerHTML = '<p class="mut">正在取数…（约几秒）</p>';
  mask.style.display = 'flex';
  fetch('/kpl-plate.json?code=' + encodeURIComponent(code))
    .then(function(r) { return r.json(); })
    .then(function(j) {
      if (j.error || !j.top) {
        body.innerHTML =
          '<p class="mut">没取到这个板块的个股数据，稍后再试。</p>';
        return;
      }
      function rows(list) {
        return list.map(function(s) {
          var cls = s.zf > 0 ? 'up' : (s.zf < 0 ? 'dn' : '');
          var zf = (s.zf > 0 ? '+' : '') + Number(s.zf).toFixed(2) + '%';
          var lb = s.lb ? '<span class="lbtag">' + ppEsc(s.lb) +
            '</span>' : '';
          return '<tr><td><span class="pstk" data-code="' + s.code +
            '">' + ppEsc(s.name) + '</span>' + lb +
            '<div class="pcode">' + s.code + '</div></td>' +
            '<td class="tg">' + ppEsc(s.tags || '—') + '</td>' +
            '<td class="n ' + cls + '">' + zf + '</td>' +
            '<td class="n">' + (Number(s.amt) / 1e8).toFixed(1) +
            '</td></tr>';
        }).join('');
      }
      var head = '<table class="pstock"><tr><th>个股</th>' +
        '<th>题材</th><th class="n">涨幅</th>' +
        '<th class="n">成交额(亿)</th></tr>';
      body.innerHTML =
        '<div class="capnote">重要个股池共 ' + j.n + ' 只 · ' +
        j.day + ' · 更新 ' + j.t + ' · 点股票名跳经典版</div>' +
        '<div class="pp-grid"><div><div class="pp-ttl">🔴 领涨</div>' +
        head + rows(j.top) + '</table></div>' +
        '<div><div class="pp-ttl">🟢 领跌</div>' +
        head + rows(j.bottom) + '</table></div></div>';
    }, function() {
      body.innerHTML = '<p class="mut">网络没通，稍后再试。</p>';
    });
}
var moodState = {kind: '', b: '', page: 1, pages: 1};
function closeMood() {
  document.getElementById('moodmask').style.display = 'none';
}
function openMood(kind, b, page, day) {
  moodState.kind = kind; moodState.b = b || '';
  moodState.page = page || 1; moodState.day = day || '';
  var mask = document.getElementById('moodmask');
  var body = document.getElementById('mp-body');
  var pager = document.getElementById('mp-pager');
  document.getElementById('mp-title').textContent = '名单加载中…';
  body.innerHTML = '<p class="mut">正在取数…（分桶名单首次点开要现抓'
    + '全市场）</p>';
  pager.innerHTML = '';
  mask.style.display = 'flex';
  var url = '/kpl-mood.json?kind=' + kind + '&b=' +
    encodeURIComponent(b || '') + '&page=' + (page || 1) +
    '&day=' + encodeURIComponent(moodState.day || '');
  fetch(url).then(function(r) { return r.json(); })
  .then(function(j) {
    if (j.error || !j.rows) {
      body.innerHTML = '<p class="mut">没取到名单，稍后再试。</p>';
      return;
    }
    moodState.pages = j.pages || 1; moodState.page = j.page || 1;
    document.getElementById('mp-title').textContent =
      j.title + ' · ' + j.n + ' 只';
    function nm(s) {
      return '<span class="pstk" data-code="' + s.code + '">' +
        ppEsc(s.name) + '</span><div class="pcode">' + s.code + '</div>';
    }
    function zf(s) {
      var cls = s.cp > 0 ? 'up' : (s.cp < 0 ? 'dn' : '');
      return '<td class="n ' + cls + '">' + (s.cp > 0 ? '+' : '') +
        Number(s.cp).toFixed(2) + '%</td>';
    }
    var head, rowsHtml;
    if (j.kind === 'zt') {
      head = '<table class="pstock"><tr><th>个股</th><th>题材</th>' +
        '<th class="n">连板</th><th class="n">封板</th>' +
        '<th class="n">封单(亿)</th></tr>';
      rowsHtml = j.rows.map(function(s) {
        return '<tr><td>' + nm(s) + '</td><td class="tg">' +
          ppEsc(s.tags || '—') + '</td><td class="n">' +
          ppEsc(s.lb || '') + '</td><td class="n">' +
          ppEsc(s.tm || '') + '</td><td class="n">' +
          (Number(s.fd) / 1e8).toFixed(2) + '</td></tr>';
      }).join('');
    } else if (j.kind === 'dt') {
      head = '<table class="pstock"><tr><th>个股</th><th>题材</th>' +
        '<th class="n">跌幅</th><th class="n">封单(亿)</th></tr>';
      rowsHtml = j.rows.map(function(s) {
        return '<tr><td>' + nm(s) + '</td><td class="tg">' +
          ppEsc(s.tags || '—') + '</td>' + zf(s) +
          '<td class="n">' + (Number(s.fd) / 1e8).toFixed(2) +
          '</td></tr>';
      }).join('');
    } else {
      head = '<table class="pstock"><tr><th>个股</th><th>题材</th>' +
        '<th class="n">涨幅</th><th class="n">成交额(亿)</th></tr>';
      rowsHtml = j.rows.map(function(s) {
        return '<tr><td>' + nm(s) + '</td><td class="tg">' +
          ppEsc(s.tags || '—') + '</td>' + zf(s) +
          '<td class="n">' + (Number(s.amt) / 1e8).toFixed(1) +
          '</td></tr>';
      }).join('');
    }
    body.innerHTML = '<div class="capnote">' + ppEsc(j.sub || '') +
      ' · ' + j.day + ' · 更新 ' + j.t + '</div>' + head +
      (rowsHtml || '<tr><td class="mut">这一档暂时没有股票</td></tr>') +
      '</table>';
    if ((j.pages || 1) > 1) {
      pager.innerHTML = '<button class="mpg" onclick="moodGo(-1)">'
        + '&lt; 上一页</button><span class="mpginfo">第 ' + j.page +
        ' / ' + j.pages + ' 页</span>' +
        '<button class="mpg" onclick="moodGo(1)">下一页 &gt;</button>';
    }
  }, function() {
    body.innerHTML = '<p class="mut">网络没通，稍后再试。</p>';
  });
}
function moodGo(d) {
  var p = moodState.page + d;
  if (p < 1 || p > (moodState.pages || 1)) return;
  openMood(moodState.kind, moodState.b, p, moodState.day);
}
document.addEventListener('click', function(ev) {
  var stkA = ev.target.closest ? ev.target.closest('a.stk') : null;
  if (stkA) {
    ev.preventDefault();
    var hp = (stkA.getAttribute('href') || '').split('code=')[1] || '';
    var code6 = hp.slice(0, 6);
    if (/^[0-9]{6}$/.test(code6)) jumpStock(code6);
    return;
  }
  var el = ev.target;
  while (el && el !== document) {
    if (el.hasAttribute && el.hasAttribute('data-mood')) {
      openMood(el.getAttribute('data-mood'),
               el.getAttribute('data-b') || '', 1,
               el.getAttribute('data-day') || '');
      return;
    }
    if (el.classList && el.classList.contains('pstk')) {
      jumpStock(el.getAttribute('data-code'));
      return;
    }
    if (el.classList && el.classList.contains('prow')) {
      openPlate(el.getAttribute('data-code'),
                el.getAttribute('data-name'));
      return;
    }
    el = el.parentNode;
  }
});
document.addEventListener('keydown', function(ev) {
  if (ev.key === 'Escape') { closePlate(); closeMood(); }
});
var fsTried = false;
function toggleFS() {
  if (document.fullscreenElement) { document.exitFullscreen(); return; }
  function fb() { if (!fsTried) { fsTried = true; fetch('/fs'); } }
  try {
    var r = document.documentElement.requestFullscreen();
    if (r && r.catch) { r.catch(fb); }
    setTimeout(function() {
      if (!document.fullscreenElement) fb();
    }, 700);
  } catch (e) { fb(); }
}
function kplRefresh() {
  var b = document.getElementById('kplrefresh');
  if (b) { b.disabled = true; b.textContent = '↻ 刷新中…'; }
  kplPoll(true).then(function() {
    if (b) { b.disabled = false; b.textContent = '↻ 刷新数据'; }
    showToast('数据已刷新');
  });
}
function plateTab(name) {
  document.getElementById('plate-top').style.display =
    (name === 'top') ? '' : 'none';
  document.getElementById('plate-all').style.display =
    (name === 'all') ? '' : 'none';
  document.getElementById('pill-pt').classList.toggle('on', name === 'top');
  document.getElementById('pill-pa').classList.toggle('on', name === 'all');
}
function idxTab(name, btn) {
  ['sh', 'cy', 'kc', 'kp'].forEach(function(n) {
    document.getElementById('idx-' + n).style.display =
      (n === name) ? '' : 'none';
  });
  var bs = btn.parentNode.querySelectorAll('.spill');
  for (var i = 0; i < bs.length; i++) bs[i].classList.remove('on');
  btn.classList.add('on');
}
function ztTab(name) {
  document.getElementById('ztwrap').style.display =
    (name === 'zt') ? '' : 'none';
  document.getElementById('dtwrap').style.display =
    (name === 'dt') ? '' : 'none';
  document.getElementById('pill-zt').classList.toggle('on', name === 'zt');
  document.getElementById('pill-dt').classList.toggle('on', name === 'dt');
}
function fpTab(name, btn) {
  ['shuli', 'dongxiang', 'yuanyin'].forEach(function(n) {
    document.getElementById('pane-' + n).style.display =
      (n === name) ? '' : 'none';
  });
  var bs = btn.parentNode.querySelectorAll('.ftab');
  for (var i = 0; i < bs.length; i++) bs[i].classList.remove('on');
  btn.classList.add('on');
}
function fpSub(name) {
  document.getElementById('sub-ld').style.display =
    (name === 'ld') ? '' : 'none';
  document.getElementById('sub-hc').style.display =
    (name === 'hc') ? '' : 'none';
  document.getElementById('pill-ld').classList.toggle('on', name === 'ld');
  document.getElementById('pill-hc').classList.toggle('on', name === 'hc');
}
"""


def _kpl_post(host, a, c, extra=None, ver="5.21.0.2", apiv="w42"):
    import uuid
    pub = {"apiv": apiv, "PhoneOSNew": "1", "VerSion": ver}
    body = dict(pub)
    body.update({"a": a, "c": c, "DeviceID": str(uuid.uuid4())})
    if extra:
        body.update(extra)
    url = (f"https://{host}.longhuvip.com/w1/api/index.php?"
           + urlencode(pub))
    req = urllib.request.Request(
        url, data=urlencode(body).encode(),
        headers={"User-Agent": _KPL_UA,
                 "Content-Type":
                     "application/x-www-form-urlencoded; charset=UTF-8"})
    with urllib.request.urlopen(req, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8", "replace"))


def _kpl_prev_day(dstr):
    d = datetime.strptime(dstr, "%Y-%m-%d") - timedelta(days=1)
    return f"{d:%Y-%m-%d}"


def _kpl_zhfu(day):
    try:
        r = _kpl_post("apphis", "HisZhangFuDetail", "HisHomeDingPan",
                      {"Day": day})
        info = r.get("info") or {}
        if info.get("ZT") is not None:
            return info
    except Exception:
        pass
    return None


def _kpl_turnover(day):
    try:
        r = _kpl_post("apphis", "GetZsReal", "StockL2History",
                      {"Day": day})
        tot = 0
        for s in r.get("StockList") or []:
            if s.get("StockID") in ("SH000001", "SZ399001"):
                tot += int(s.get("turnover") or 0)
        return tot or None
    except Exception:
        return None


def _kpl_progress(now):
    mins = now.hour * 60 + now.minute
    done = 0
    for a, b in ((570, 690), (780, 900)):
        if mins >= b:
            done += b - a
        elif mins > a:
            done += mins - a
    return done / 240.0


def _tx_index_minute(code="sh000001"):
    u = ("https://web.ifzq.gtimg.cn/appstock/app/minute/query?code=" + code)
    req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=15) as r:
        dd = json.loads(r.read().decode("utf-8"))
    node = ((dd.get("data") or {}).get(code)) or {}
    return {"mins": ((node.get("data") or {}).get("data")) or [],
            "qt": ((node.get("qt") or {}).get(code)) or []}


def _yahoo_chart(enc):
    u = ("https://query1.finance.yahoo.com/v8/finance/chart/" + enc +
         "?interval=5m&range=1d")
    req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=15) as r:
        dd = json.loads(r.read().decode("utf-8"))
    res = ((dd.get("chart") or {}).get("result") or [None])[0]
    if not res:
        return None
    meta = res.get("meta") or {}
    closes = ((((res.get("indicators") or {}).get("quote") or [{}])[0]
               .get("close")) or [])
    return {"price": meta.get("regularMarketPrice"),
            "pre": meta.get("chartPreviousClose"),
            "closes": [c for c in closes if c]}


def _sina_hf(codes):
    u = "https://hq.sinajs.cn/list=" + ",".join(codes)
    req = urllib.request.Request(
        u, headers={"User-Agent": "Mozilla/5.0",
                    "Referer": "https://finance.sina.com.cn"})
    with urllib.request.urlopen(req, timeout=15) as r:
        text = r.read().decode("gbk", "replace")
    out = {}
    for code in codes:
        m = re.search(r'hq_str_' + code + r'="([^"]*)"', text)
        if m:
            out[code] = m.group(1).split(",")
    return out


_WW_CODES = (("hf_NK", "日经225期货"), ("hf_NQ", "纳指期货"),
             ("hf_CHA50CFD", "A50期货"), ("hf_GC", "黄金"),
             ("hf_CL", "原油"))


def _waiwei():
    raw = _sina_hf([c for c, _ in _WW_CODES])
    items = []
    for code, name in _WW_CODES:
        f = raw.get(code) or []
        if len(f) > 8:
            try:
                items.append({"name": name, "price": float(f[0]),
                              "pre": float(f[7]), "open": float(f[8]),
                              "hi": float(f[4]), "lo": float(f[5])})
            except ValueError:
                pass
    return {"items": items, "kospi": _yahoo_chart("%5EKS11")}


def _em_dtpool(day):
    tpl = ("https://push2ex.eastmoney.com/getTopicDTPool"
           "?ut=7eea3edcaed734bea9cbfc24409ed989&dpt=wz.ztzt&Pageindex=0"
           "&pagesize=100&sort=fund:asc&date=" + day.replace("-", ""))
    dd, _via = _em_get_json(tpl, "ztpool")
    if not dd:
        return []
    return ((dd.get("data") or {}).get("pool")) or []



def _kpl_fetch_all():
    # 并行抓（2026-11-08 用户定：点击时现加载、不要后台预热；
    # 原串行约 20 个接口要 30 秒以上，并行后压到几秒）
    from concurrent.futures import ThreadPoolExecutor
    now = datetime.now(LOCAL_TZ)
    today = f"{now:%Y-%m-%d}"

    def _try(fn):
        try:
            return fn()
        except Exception:
            return None

    def _mood():
        r = _kpl_post("apphwhq", "MoodNumCount", "MarketMood",
                      {"Red": "0"}, ver="6.2.20.2", apiv="w47")
        return r.get("list") or {}

    def _info_chain():
        day, info = today, None
        for _ in range(5):
            info = _kpl_zhfu(day)
            if info:
                break
            day = _kpl_prev_day(day)
        if not info:
            return today, {}
        return day, info

    with ThreadPoolExecutor(max_workers=16) as ex:
        f_mood = ex.submit(_try, _mood)
        f_info = ex.submit(_info_chain)
        # 不依赖交易日的先一并发出去，与定日链并行（省一截串行等待）
        f_early = {
            "tianti": ex.submit(_try, lambda: _kpl_post(
                "apphwhq", "GetZhangTingTianTi_W47", "FuPanLa",
                {"Red": "0"}, ver="6.2.20.2", apiv="w47")),
            "zhibo": ex.submit(_try, lambda: _kpl_post(
                "apphwhq", "ZhiBoContent", "ConceptionPoint",
                {"index": "0", "Red": "0"}, ver="6.2.20.2", apiv="w47")),
            "idx": ex.submit(_try,
                             lambda: _tx_index_minute("sh000001")),
            "idxcy": ex.submit(_try,
                               lambda: _tx_index_minute("sz399006")),
            "idxkc": ex.submit(_try,
                               lambda: _tx_index_minute("sh000688")),
            "idxrh": ex.submit(_try, _waiwei),
        }
        day, info = f_info.result()
        mood = f_mood.result() or {}

        def _turn_chain():
            turn = _kpl_turnover(day)
            yday, yturn = _kpl_prev_day(day), None
            for _ in range(5):
                yturn = _kpl_turnover(yday)
                if yturn:
                    break
                yday = _kpl_prev_day(yday)
            return turn, yturn

        def _plate_page(_ix):
            url = ("https://apphq.longhuvip.com/w1/api/index.php?Order=1"
                   f"&a=RealRankingInfo&st=50&Index={_ix}&apiv=w21"
                   "&Type=1&c=ZhiShuRanking&ZSType=7")
            req = urllib.request.Request(
                url, headers={"User-Agent": _KPL_UA})
            with urllib.request.urlopen(req, timeout=10) as resp:
                r = json.loads(resp.read().decode("utf-8", "replace"))
            return r.get("list") or []

        def _plates():
            plates, seen = [], set()
            futs = [ex.submit(_plate_page, ix)
                    for ix in range(0, 300, 50)]
            for fu in futs:
                for row in fu.result():
                    if len(row) >= 15 and row[0] not in seen:
                        seen.add(row[0])
                        plates.append({"code": row[0], "name": row[1],
                                       "qd": row[2], "zf": row[3],
                                       "zl": row[6], "jg": row[14]})
            plates.sort(key=lambda p: -(p["qd"] or 0))
            return plates

        futs = {
            "turn": ex.submit(_try, _turn_chain),
            "plates": ex.submit(_try, _plates),
            "pmld": ex.submit(_try, lambda: _kpl_post(
                "apphwhq", "GetPMSL_PMLD", "FuPanLa",
                {"st": "60", "Index": "0", "Date": day, "Red": "0"},
                ver="6.2.20.2", apiv="w47")),
            "kqxy": ex.submit(_try, lambda: _kpl_post(
                "apphwhq", "GetPMSL_KQXY", "FuPanLa",
                {"Date": day, "Red": "0"}, ver="6.2.20.2", apiv="w47")),
            "ztyy": ex.submit(_try, lambda: _kpl_post(
                "apphis", "GetPlateInfo_w38", "HisLimitResumption",
                {"st": "100", "Index": "0", "Date": day, "Red": "0"},
                ver="6.2.20.2", apiv="w47")),
            "dtpool": ex.submit(_try, lambda: _em_dtpool(day)),
        }
        if day != today:
            # 开盘啦历史口径还没出今日（盘中/盘前）：今日涨跌停名单
            # 与涨跌分布改走实时源（东财池＋全市场快照），不再整卡
            # 停在上一交易日（2026-11-09 用户盘中截图定位）
            futs["ztpool_t"] = ex.submit(_try,
                                         lambda: _em_ztpool(today))
            futs["dtpool_t"] = ex.submit(_try,
                                         lambda: _em_dtpool(today))
            futs["snap"] = ex.submit(_try, lambda: _fm_snapshot()[0])
        futs.update(f_early)
        turn, yturn = futs["turn"].result() or (None, None)
        plates = futs["plates"].result() or []
        # 板块强度自己的抓取时间：源头偶发给新旧混合的陈旧榜，
        # 共享 t 会被快刷一直往前写、掩盖其陈旧——板块卡只认
        # 这个时间（v82，2026-11-11 用户截图定位）
        plates_t = f"{datetime.now(LOCAL_TZ):%H:%M:%S}"
        pmld = futs["pmld"].result() or {}
        kqxy = futs["kqxy"].result() or {}
        tianti = futs["tianti"].result() or {}
        ztyy = futs["ztyy"].result() or {}
        zhibo = futs["zhibo"].result() or {}
        dtpool = futs["dtpool"].result() or []
        idx_min = futs["idx"].result() or {}
        idx_cy = futs["idxcy"].result() or {}
        idx_kc = futs["idxkc"].result() or {}
        idx_rh = futs["idxrh"].result() or {}
        live_day, buckets_live = None, None
        if day != today and "ztpool_t" in futs:
            ztp = futs["ztpool_t"].result() or []
            if ztp:
                live_day = today
                ztyy = _em_zt_to_ztyy(ztp, today)
                dtp = futs["dtpool_t"].result() or []
                if dtp:
                    dtpool = dtp
                snap = futs["snap"].result() or []
                if snap:
                    buckets_live = _fm_bucket_counts(snap)
    prog = _kpl_progress(now)
    forecast = None
    if turn:
        forecast = turn / prog if 0.02 < prog < 1 else turn
    # 龙虎榜动向页面上已撤除（v12），不再白抓一趟
    return {"t": f"{now:%H:%M:%S}", "day": day, "live_day": live_day,
            "buckets_live": buckets_live, "mood": mood,
            "info": info, "turn": turn, "yturn": yturn,
            "forecast": forecast, "plates": plates,
            "plates_t": plates_t,
            "pmld": pmld.get("List") or [], "kqxy": kqxy.get("List") or [],
            "tianti": tianti.get("StockList") or [],
            # 天梯接口忽略 Date 参数、只回最新已发布的一期，权威日期
            # 在响应顶层 Date 字段里，存下来供页面标注（防把上一
            # 交易日的梯子当成当日的，2026-11-09 晚实测定位）
            "tianti_date": tianti.get("Date") or "",
            "lhb": [], "ztyy": ztyy,
            "zhibo": zhibo.get("List") or [], "dtpool": dtpool,
            "idx": idx_min, "idxcy": idx_cy, "idxkc": idx_kc,
            "idxrh": idx_rh}


def _kpl_data():
    ts = time.time()
    if _KPL_CACHE["data"] and ts - _KPL_CACHE["ts"] < 10:
        return _KPL_CACHE["data"]
    data = _kpl_fetch_all()
    if data["info"] or data["plates"] or data["mood"]:
        _KPL_CACHE.update(ts=ts, data=data)
        _kpl_save_seed(data)
        return data
    return _KPL_CACHE["data"] or data


_KPL_FAST_CACHE = {"ts": 0.0, "data": None}


def _kpl_fetch_fast(day):
    # 只抓重点卡（市场人气＋指数走势）的轻量并行刷新
    from concurrent.futures import ThreadPoolExecutor

    def _try(fn):
        try:
            return fn()
        except Exception:
            return None

    def _mood():
        r = _kpl_post("apphwhq", "MoodNumCount", "MarketMood",
                      {"Red": "0"}, ver="6.2.20.2", apiv="w47")
        return r.get("list") or {}

    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {
            "mood": ex.submit(_try, _mood),
            "info": ex.submit(_try, lambda: _kpl_zhfu(day)),
            "turn": ex.submit(_try, lambda: _kpl_turnover(day)),
            "idx": ex.submit(_try,
                             lambda: _tx_index_minute("sh000001")),
            "idxcy": ex.submit(_try,
                               lambda: _tx_index_minute("sz399006")),
            "idxkc": ex.submit(_try,
                               lambda: _tx_index_minute("sh000688")),
            "idxrh": ex.submit(_try, _waiwei),
        }
        out = {k: f.result() for k, f in futs.items()}
    now = datetime.now(LOCAL_TZ)
    turn = out.get("turn")
    prog = _kpl_progress(now)
    out["forecast"] = turn / prog if turn and 0.02 < prog < 1 else turn
    out["t"] = f"{now:%H:%M:%S}"
    return out


def _kpl_fast_data():
    ts = time.time()
    if _KPL_FAST_CACHE["data"] and ts - _KPL_FAST_CACHE["ts"] < 3:
        return _KPL_FAST_CACHE["data"]
    base = _KPL_CACHE["data"] or _kpl_data()
    fresh = _kpl_fetch_fast(base["day"])
    merged = dict(base)
    for k in ("mood", "turn", "forecast",
              "idx", "idxcy", "idxkc", "idxrh"):
        if fresh.get(k) is not None:
            merged[k] = fresh[k]
    if fresh.get("info"):
        merged["info"] = fresh["info"]
    merged["t"] = fresh["t"]
    _KPL_CACHE["data"] = merged
    _KPL_FAST_CACHE.update(ts=ts, data=merged)
    return merged


_PLATE_CACHE = {}


def _kpl_plate_stocks(code, day):
    # 板块重要个股池：ZhiShuStockList_W8 二十种排序标签各取一页，
    # 合并去重后按涨幅自排领涨/领跌（单板块缓存 60 秒）
    now_ts = time.time()
    hit = _PLATE_CACHE.get(code)
    if hit and now_ts - hit[0] < 60 and hit[1].get("day") == day:
        return hit[1]
    from concurrent.futures import ThreadPoolExecutor

    def one(t):
        extra = {"PlateID": code, "Date": day, "Type": str(t),
                 "st": "30", "Index": "0", "Order": "1", "TSZB": "0",
                 "old": "1", "IsZZ": "0", "IsKZZType": "0",
                 "TSZB_Type": "0", "filterType": "0"}
        for _ in range(2):
            try:
                r = _kpl_post("apphis", "ZhiShuStockList_W8",
                              "ZhiShuRanking", dict(extra),
                              ver="5.23.0.4", apiv="w44")
                return r.get("list") or []
            except Exception:
                continue
        return []

    pool = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        for lst in ex.map(one, range(20)):
            for row in lst:
                if len(row) > 38 and row[0]:
                    pool[row[0]] = row

    def zf(r):
        return r[6] if isinstance(r[6], (int, float)) else 0

    rows = sorted(pool.values(), key=lambda r: -zf(r))

    def pack(r):
        return {"code": str(r[0]), "name": str(r[1]),
                "tags": str(r[4] or "") if len(r) > 4 else "",
                "zf": zf(r), "amt": r[7] or 0,
                "lb": str(r[23]) if len(r) > 23 and r[23] else ""}

    out = {"top": [pack(r) for r in rows[:10]],
           "bottom": [pack(r) for r in rows[-10:]][::-1],
           "n": len(rows), "day": day,
           "t": datetime.now(LOCAL_TZ).strftime("%H:%M:%S")}
    _PLATE_CACHE[code] = (now_ts, out)
    return out

_TAG_CACHE = {}
_FM_CACHE = {"ts": 0.0, "rows": None, "src": ""}


def _kpl_concept_tags(code):
    """开盘啦 F10 概念题材：取前三个概念名作题材标签（按日缓存）。"""
    key = (datetime.now(LOCAL_TZ).strftime("%Y-%m-%d"), str(code))
    if key in _TAG_CACHE:
        return _TAG_CACHE[key]
    tags = ""
    for _ in range(2):
        try:
            r = _kpl_post("apparticle", "GetConceptJXBKw23",
                          "StockF10Basic",
                          {"StockID": str(code), "Red": "0"},
                          ver="6.2.20.2", apiv="w47")
            names = [str(x.get("CName") or "")
                     for x in (r.get("List") or [])]
            tags = "、".join([n for n in names if n][:3])
            break
        except Exception:
            tags = ""
    if len(_TAG_CACHE) > 8000:
        _TAG_CACHE.clear()
    _TAG_CACHE[key] = tags
    return tags


_FM_LOCK = threading.Lock()
_FM_SRC_PATH = os.path.join(APP_DIR, "kpl_fm_src.txt")
_FM_SEED_PATH = os.path.join(APP_DIR, "kpl_fm_seed.json")


def _fm_pull_sina():
    """新浪行情中心全市场（沪深）：58 页并发，页面级重试。"""
    from concurrent.futures import ThreadPoolExecutor

    def sina_page(pn):
        u = ("http://vip.stock.finance.sina.com.cn/quotes_service/"
             "api/json_v2.php/Market_Center.getHQNodeData"
             f"?page={pn}&num=100&sort=changepercent&asc=0&node=hs_a")
        req = urllib.request.Request(
            u, headers={"User-Agent": "Mozilla/5.0",
                        "Referer": "https://finance.sina.com.cn/"})
        for _ in range(2):
            try:
                with _open_direct(req, timeout=10) as resp:
                    arr = json.loads(resp.read().decode("gbk", "replace"))
                if isinstance(arr, list):
                    return arr
            except Exception:
                continue
        return []

    srows = []
    with ThreadPoolExecutor(max_workers=12) as ex:
        for arr in ex.map(sina_page, range(1, 59)):
            srows.extend(arr)
    out = []
    for x in srows:
        try:
            out.append({"code": str(x.get("code") or ""),
                        "name": str(x.get("name") or ""),
                        "cp": float(x.get("changepercent") or 0),
                        "amt": float(x.get("amount") or 0),
                        "hs": float(x.get("turnoverratio") or 0),
                        "ind": ""})
        except (TypeError, ValueError):
            continue
    if len(out) >= 4500:
        return out, "新浪快照"
    return None


def _fm_pull_em():
    """东财 clist 全量（含北交所）：第 1 页只探活一轮，不通立刻放弃，
    不让失败路径拖住另一源。"""
    from concurrent.futures import ThreadPoolExecutor
    fs = "m:0+t:6,m:0+t:80,m:1+t:2,m:1+t:23,m:0+t:81+s:2048"
    tpl = ("https://{host}/api/qt/clist/get?pn={pn}&pz=100&po=1&np=1"
           "&ut=bd1d9ddb04089700cf9c27f6f7426281&fltt=2&invt=2&fid=f3"
           f"&fs={fs}&fields=f2,f3,f6,f8,f12,f14,f100")

    def em_page(pn, tries=2):
        for _ in range(tries):
            try:
                j, _via = _em_get_json(tpl.replace("{pn}", str(pn)),
                                       f"fm{pn}")
                d = (j or {}).get("data") or {}
                if d.get("diff"):
                    return d["diff"], d.get("total") or 0
            except Exception:
                continue
        return [], 0

    first, total = em_page(1, tries=1)
    if not first or not total:
        return None
    rows = list(first)
    pages = (total + 99) // 100
    if pages > 1:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for diff, _t in ex.map(lambda pn: em_page(pn, 2),
                                   range(2, pages + 1)):
                rows.extend(diff)
    if len(rows) < total * 0.97:
        return None
    out = [{"code": str(r.get("f12") or ""),
            "name": str(r.get("f14") or ""),
            "cp": r.get("f3"), "amt": r.get("f6") or 0,
            "hs": r.get("f8") or 0,
            "ind": str(r.get("f100") or "")} for r in rows]
    return out, "东财快照"


def _fm_snapshot():
    """人气分桶名单用全市场快照：点击时才拉。上次成功的源优先，
    内存缓存 120 秒；落盘种子 300 秒内可用，服务重启后首次点开
    也不必现抓。并发点击只拉一趟。"""
    now_ts = time.time()
    if _FM_CACHE["rows"] is not None and now_ts - _FM_CACHE["ts"] < 120:
        return _FM_CACHE["rows"], _FM_CACHE["src"]
    with _FM_LOCK:
        now_ts = time.time()
        if (_FM_CACHE["rows"] is not None
                and now_ts - _FM_CACHE["ts"] < 120):
            return _FM_CACHE["rows"], _FM_CACHE["src"]
        today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
        try:
            with open(_FM_SEED_PATH, encoding="utf-8") as f:
                seed = json.load(f)
            if (seed.get("day") == today and seed.get("rows")
                    and now_ts - float(seed.get("ts") or 0) < 300):
                _FM_CACHE.update(ts=float(seed["ts"]),
                                 rows=seed["rows"],
                                 src=seed.get("src") or "")
                return seed["rows"], seed.get("src") or ""
        except Exception:
            pass
        order = ["em", "sina"]
        try:
            with open(_FM_SRC_PATH, encoding="utf-8") as f:
                last = f.read().strip()
            if last in ("sina", "em"):
                order = [last] + [s for s in order if s != last]
        except Exception:
            pass
        out, src = [], ""
        for which in order:
            got = _fm_pull_sina() if which == "sina" else _fm_pull_em()
            if got:
                out, src = got
                try:
                    with open(_FM_SRC_PATH, "w", encoding="utf-8") as f:
                        f.write(which)
                except Exception:
                    pass
                break
        out = [r for r in out
               if r["code"] and isinstance(r["cp"], (int, float))]
        _FM_CACHE.update(ts=now_ts, rows=out, src=src)
        if out:
            try:
                with open(_FM_SEED_PATH, "w", encoding="utf-8") as f:
                    json.dump({"day": today, "ts": now_ts, "src": src,
                               "rows": out}, f)
            except Exception:
                pass
        return out, src


_FM_BKEYS = ["zt", "gt7", "b75", "b52", "b20", "flat",
             "d02", "d25", "d57", "d7", "dt"]
_FM_BLABEL = {"zt": "涨停", "gt7": ">7%", "b75": "7~5%", "b52": "5~2%",
              "b20": "2~0%", "flat": "平", "d02": "0~2%", "d25": "2~5%",
              "d57": "5~7%", "d7": "7%<", "dt": "跌停"}


def _fm_limit_pct(code):
    if code.startswith(("300", "301", "688", "689")):
        return 19.7
    if code.startswith(("4", "8", "920")):
        return 29.7
    return 9.75


def _fm_bucket_key(cp, code):
    lp = _fm_limit_pct(code)
    if cp >= lp:
        return "zt"
    if cp > 7:
        return "gt7"
    if cp >= 5:
        return "b75"
    if cp > 2:
        return "b52"
    if cp > 0:
        return "b20"
    if cp == 0:
        return "flat"
    if cp > -2:
        return "d02"
    if cp >= -5:
        return "d25"
    if cp > -7:
        return "d57"
    if cp > -lp:
        return "d7"
    return "dt"


def _kpl_mood_popup(kind, b, page, day=""):
    """人气卡点击名单：点击才取数。zt=开盘啦涨停原因口径，
    dt=东财跌停池，bucket=全市场快照自算分桶（分页，每页 30）。
    day 以人气卡自身日期为准（点哪张卡看哪天）。"""
    if not day:
        base = _KPL_CACHE.get("data") or _kpl_seed() or {}
        day = base.get("day") or datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
    tnow = datetime.now(LOCAL_TZ).strftime("%H:%M:%S")
    if kind == "zt":
        r = _kpl_post("apphis", "GetPlateInfo_w38", "HisLimitResumption",
                      {"st": "100", "Index": "0", "Date": day, "Red": "0"},
                      ver="6.2.20.2", apiv="w47") or {}
        rows = []
        for sec in r.get("list") or []:
            for s in sec.get("StockList") or []:
                if len(s) >= 10:
                    rows.append({"code": str(s[0]), "name": str(s[1]),
                                 "tags": str(sec.get("ZSName") or ""),
                                 "lb": str(s[9] or ""), "tm": _hm(s[6]),
                                 "fd": s[8] or 0})
        rows = [x for x in rows if "ST" not in x["name"].upper()]
        sub = "开盘啦涨停原因口径 · 按封单从大到小 · 点股票名跳经典版"
        if not rows:
            # 盘中开盘啦还没出今日名单：直接用东财涨停池（实时）
            for r in (_em_ztpool(day) or []):
                nm = str(r.get("n") or "")
                if "ST" in nm.upper():
                    continue
                rows.append({"code": str(r.get("c") or ""), "name": nm,
                             "tags": str(r.get("hybk") or ""),
                             "lb": _zt_lb_label(r.get("zttj"),
                                                r.get("lbc") or 0),
                             "tm": _hm(_fbt_epoch(day, r.get("fbt"))),
                             "fd": r.get("fund") or 0})
            if rows:
                sub = ("东方财富涨停池口径（今日实时） · "
                       "按封单从大到小 · 点股票名跳经典版")
        try:
            pool = _em_ztpool(day) or []
            pcodes = {str(x.get("c") or "") for x in pool}
            if pcodes:
                rows = [x for x in rows if x["code"] in pcodes]
        except Exception:
            pass
        rows.sort(key=lambda x: -(x["fd"] or 0))
        return {"kind": "zt", "title": "实际涨停", "rows": rows,
                "n": len(rows), "page": 1, "pages": 1, "day": day,
                "t": tnow,
                "sub": sub}
    if kind == "dt":
        pool = [x for x in (_em_dtpool(day) or [])
                if "ST" not in str(x.get("n") or "").upper()]
        rows = [{"code": str(x.get("c") or ""),
                 "name": str(x.get("n") or ""),
                 "tags": str(x.get("hybk") or ""),
                 "cp": x.get("zdp") or 0, "fd": x.get("fund") or 0}
                for x in pool]
        rows.sort(key=lambda x: -(x["fd"] or 0))
        return {"kind": "dt", "title": "实际跌停", "rows": rows,
                "n": len(rows), "page": 1, "pages": 1, "day": day,
                "t": tnow,
                "sub": "东方财富跌停池口径 · 按封单从大到小 · 点股票名跳经典版"}
    rows_all, src = _fm_snapshot()
    sel = []
    for r in rows_all:
        if "ST" in r["name"].upper():
            continue
        if _fm_bucket_key(r["cp"], r["code"]) == b:
            sel.append(r)
    if b in ("zt", "gt7", "b75", "b52", "b20"):
        sel.sort(key=lambda r: -r["cp"])
    elif b == "flat":
        sel.sort(key=lambda r: -(r["amt"] or 0))
    else:
        sel.sort(key=lambda r: r["cp"])
    n = len(sel)
    per = 30
    pages = max(1, (n + per - 1) // per)
    page = min(max(1, page), pages)
    chunk = sel[(page - 1) * per: page * per]
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=10) as ex:
        tags = list(ex.map(lambda r: _kpl_concept_tags(r["code"]), chunk))
    rows = [{"code": r["code"], "name": r["name"],
             "tags": tg or r["ind"] or "—", "cp": r["cp"],
             "amt": r["amt"] or 0, "hs": r["hs"] or 0}
            for r, tg in zip(chunk, tags)]
    return {"kind": "bucket", "title": _FM_BLABEL.get(b, b) + " 档",
            "rows": rows, "n": n, "page": page, "pages": pages,
            "day": day, "t": tnow,
            "sub": f"{src}自算分桶（剔ST）· 与开盘啦卡片家数略有差异"
                   "（统计口径不同）· 题材为开盘啦概念"}


def _kpl_buckets(info):
    def g(k):
        try:
            return int(info.get(k) or 0)
        except (TypeError, ValueError):
            return 0
    return [("涨停", g("ZT"), "#a61e1e"),
            (">7%", g("8") + g("9") + g("10"), "#c22f2f"),
            ("7~5%", g("6") + g("7"), "#d64545"),
            ("5~2%", g("3") + g("4") + g("5"), "#e0655f"),
            ("2~0%", g("1") + g("2"), "#e88a84"),
            ("平", g("0"), "#8d99a8"),
            ("0~2%", g("-1") + g("-2"), "#7fb98a"),
            ("2~5%", g("-3") + g("-4") + g("-5"), "#4da763"),
            ("5~7%", g("-6") + g("-7"), "#2f9257"),
            ("7%<", g("-8") + g("-9") + g("-10"), "#1e7d46"),
            ("跌停", g("DT"), "#145c34")]


def _em_quote_url(code):
    """东财个股页链接：手机上点开会唤起东财 App 个股页
    （2026-12-17 用户手机实测），电脑上是网页版。"""
    c = str(code or "")
    if c.startswith("920"):
        p = "bj"
    elif c[:1] in ("6", "9"):
        p = "sh"
    elif c[:1] in ("4", "8"):
        p = "bj"
    else:
        p = "sz"
    return f"https://quote.eastmoney.com/{p}{c}.html"


def _is_mobile_ua(handler):
    ua = handler.headers.get("User-Agent", "") or ""
    return any(k in ua for k in ("Android", "iPhone", "iPad", "iPod"))


def _stk(code, name):
    return (f'<a class="stk" href="/jump?code={_esc(str(code or ""))}" '
            f'title="在经典版打开">{_esc(str(name or ""))}</a>')


def _hm(ts):
    try:
        return datetime.fromtimestamp(int(ts), LOCAL_TZ).strftime("%H:%M")
    except (TypeError, ValueError, OSError):
        return ""


def _kpl_fragments(d):
    info, mood = d["info"], d["mood"]

    def mi(k, ik):
        v = mood.get(k)
        if v is None:
            v = info.get(ik)
        try:
            return int(v)
        except (TypeError, ValueError):
            return 0

    zt_n, dt_n = mi("ZTJS", "SJZT"), mi("DTJS", "SJDT")
    sz, xd = mi("SZJS", "SZJS"), mi("XDJS", "XDJS")
    buckets = d.get("buckets_live") or _kpl_buckets(info)
    daylab = d.get("live_day") or d["day"]
    mx = max([b[1] for b in buckets] + [1])
    cols = []
    for bi, (label, n, color) in enumerate(buckets):
        h = max(3, round(n / mx * 96))
        cols.append(
            f'<div class="bk moodclk" data-mood="bucket" '
            f'data-b="{_FM_BKEYS[bi]}" data-day="{daylab}" '
            f'title="点开看名单">'
            f'<div class="bkn">{n}</div>'
            f'<div class="bkbar" style="height:{h}px;background:{color}"></div>'
            f'<div class="bkl">{label}</div></div>')
    tot = max(sz + xd, 1)
    wpct = round(sz / tot * 100, 1)
    turn, fc, yt = d["turn"], d["forecast"], d["yturn"]
    vol_html = ""
    if turn:
        line = (f'<div class="volrow"><span class="voltag a">沪深</span>'
                f'实际量能 <b>{turn / 1e8:.0f}亿</b></div>')
        if fc and yt:
            diff = fc - yt
            pct = diff / yt * 100
            word = "放量" if diff >= 0 else "缩量"
            cls = "up" if diff >= 0 else "dn"
            line += (f'<div class="volrow"><span class="voltag b">今日</span>'
                     f'预测量能 <b>{fc / 1e8:.0f}亿</b>'
                     f'<span class="{cls}">({pct:+.2f}%，'
                     f'{word}{abs(diff) / 1e8:.0f}亿)</span></div>')
        vol_html = f'<div class="vol">{line}</div>'
    mood_html = (
        f'<div class="khead"><span>📊 市场人气</span>'
        f'<span class="kday">{daylab}'
        f'{" · 盘中实时" if d.get("live_day") else ""} · 更新 {d["t"]}</span></div>'
        f'<div class="bignum"><div class="moodclk" data-mood="zt" '
        f'data-day="{daylab}" title="点开看名单">实际涨停 '
        f'<b class="up">{zt_n}</b> 家'
        f'<span class="knote">（过滤ST股）</span></div>'
        f'<div class="moodclk" data-mood="dt" '
        f'data-day="{daylab}" title="点开看名单">实际跌停 '
        f'<b class="dn">{dt_n}</b> 家'
        f'<span class="knote">（过滤ST股）</span></div></div>'
        f'<div class="bks">{"".join(cols)}</div>'
        f'<div class="split"><div class="sup" style="width:{wpct}%"></div>'
        f'</div>'
        f'<div class="splitlab"><span class="up">涨 {sz} 家</span>'
        f'<span class="dn">跌 {xd} 家</span></div>'
        + vol_html)

    # ---- 板块强度：只看最强 5 + 最弱 5 ----
    plates = d["plates"]

    def prow(p):
        qd = p["qd"]
        qds = f"{qd:.0f}" if isinstance(qd, (int, float)) else str(qd)
        return (f'<tr class="prow" data-code="{_esc(str(p["code"]))}" '
                f'data-name="{_esc(str(p["name"]))}">'
                f'<td><div class="pname">{_esc(str(p["name"]))}</div>'
                f'<div class="pcode">{_esc(str(p["code"]))}</div></td>'
                f'<td class="qd">{qds}</td></tr>')

    if len(plates) <= 10:
        prows = "".join(prow(p) for p in plates)
    else:
        prows = "".join(prow(p) for p in plates[:5])
        prows += ('<tr class="sep"><td colspan="2">'
                  f'··· 共 {len(plates)} 个板块 ···</td></tr>')
        prows += "".join(prow(p) for p in plates[-5:])
    if not plates:
        prows = '<tr><td class="mut">暂无数据</td></tr>'
    _pthead = ('<table class="ptab"><tr><th>板块</th>'
               '<th style="text-align:right">强度</th></tr>')
    _pt = d.get("plates_t") or d["t"]
    plate_html = (f'<div class="capnote">板块数据 {_pt} · 最强与最弱'
                  ' · 点板块看领涨领跌</div>'
                  + _pthead + prows + "</table>")
    allrows = "".join(prow(p) for p in plates)
    plateall_html = (f'<div class="capnote">共 {len(plates)} 个板块 · '
                     '按强度从高到低，点板块看领涨领跌</div>'
                     + _pthead
                     + (allrows or '<tr><td class="mut">暂无数据</td></tr>')
                     + "</table>")

    # ---- 涨停（按封单排，来自涨停原因数据）/ 跌停（东财池，按封单排）----
    ztrows = []
    for sec in (d.get("ztyy") or {}).get("list") or []:
        for s in sec.get("StockList") or []:
            if len(s) >= 10:
                ztrows.append({
                    "code": s[0], "name": s[1], "fd": s[8] or 0,
                    "lb": s[9], "t": s[6],
                    "plate": sec.get("ZSName", "")})
    ztrows.sort(key=lambda r: -(r["fd"] or 0))
    ztrs = "".join(
        f'<tr><td>{_stk(r["code"], r["name"])}'
        f'<div class="mut">{_esc(str(r["code"]))} · '
        f'{_esc(str(r["plate"]))}</div></td>'
        f'<td class="r">{_hm(r["t"])}</td>'
        f'<td class="r">{_esc(str(r["lb"]))}</td>'
        f'<td class="r"><b>{(r["fd"] or 0) / 1e8:.2f}亿</b></td></tr>'
        for r in ztrows)
    zt_html = (f'<div class="capnote">共 {len(ztrows)} 只 · 按封单从大到小'
               f'{"（今日实时 · 东财池口径）" if d.get("live_day") else ""}</div>'
               '<table class="zttable"><tr><td class="mut">股票</td>'
               '<td class="mut r">封板</td><td class="mut r">连板</td>'
               '<td class="mut r">封单</td></tr>'
               + (ztrs or '<tr><td class="mut">暂无数据</td></tr>') + "</table>")
    dtpool = sorted(d.get("dtpool") or [],
                    key=lambda r: -(r.get("fund") or 0))
    dttrs = "".join(
        f'<tr><td>{_stk(r.get("c"), r.get("n"))}'
        f'<div class="mut">{_esc(str(r.get("c") or ""))} · '
        f'{_esc(str(r.get("hybk") or ""))}</div></td>'
        f'<td class="r dn">{(r.get("zdp") or 0):+.2f}%</td>'
        f'<td class="r"><b>{(r.get("fund") or 0) / 1e8:.2f}亿</b></td></tr>'
        for r in dtpool)
    dt_html = (f'<div class="capnote">共 {len(dtpool)} 只 · 按封单从大到小'
               f'（{"今日实时 · " if d.get("live_day") else ""}东方财富口径）</div>'
               '<table class="zttable"><tr><td class="mut">股票</td>'
               '<td class="mut r">跌幅</td><td class="mut r">封单</td></tr>'
               + (dttrs or '<tr><td class="mut">暂无数据</td></tr>') + "</table>")

    # ---- 大盘直播 ----
    zb_items = []
    for it in (d.get("zhibo") or [])[:30]:
        chips = ""
        stocks = it.get("Stock") or []
        if stocks:
            cs = []
            for s in stocks[:6]:
                if isinstance(s, (list, tuple)) and len(s) >= 3:
                    zf = s[2]
                    zfs = (f'<span class="{"up" if (zf or 0) >= 0 else "dn"}">'
                           f'{zf:+.2f}%</span>'
                           if isinstance(zf, (int, float)) else "")
                    cs.append(f'<span class="zbchip">{_stk(s[0], s[1])} '
                              f'{zfs}</span>')
            if cs:
                chips = f'<div class="zbchips">{"".join(cs)}</div>'
        zb_items.append(
            f'<div class="zbitem"><div class="zbtime">'
            f'{_hm(it.get("Time"))}</div>'
            f'<div><div class="zbtext">{_esc(str(it.get("Comment") or ""))}'
            f'</div>{chips}</div></div>')
    zb_html = "".join(zb_items) or '<p class="mut">暂无直播内容</p>'

    # ---- 盘面亮点 ----
    ld_items = []
    for it in d.get("pmld") or []:
        sx = it.get("TagShuXing")
        tcls = "dn" if sx == 0 else ("mid" if sx == 1 else "up")
        links = "、".join(
            _stk(s[0], s[1]) for s in (it.get("StockList") or [])
            if isinstance(s, (list, tuple)) and len(s) >= 2)
        ld_items.append(
            f'<div class="tlitem"><div class="tltime">'
            f'{_hm(it.get("TimeMin"))}</div><div class="tlmain">'
            f'<div class="tlrow"><span class="tag {tcls}">'
            f'{_esc(str(it.get("TagName") or ""))}</span>{links}</div>'
            f'<div class="tldetail">'
            f'{_esc(str(it.get("Detail") or ""))}</div></div>'
            f'<div class="tlplate">{_esc(str(it.get("ZSName") or ""))}</div>'
            f'</div>')
    ld_html = "".join(ld_items) or '<p class="mut">暂无数据</p>'

    # ---- 大幅回撤 ----
    hctrs = "".join(
        f'<tr><td>{_stk(r[0], r[1])}'
        f'<div class="mut">{_esc(str(r[6] or ""))}</div></td>'
        f'<td class="r {"up" if str(r[2]).startswith("+") else "dn"}">'
        f'{_esc(str(r[2]))}</td>'
        f'<td class="r dn">{(r[3] or 0):.2f}%</td></tr>'
        for r in (d.get("kqxy") or [])
        if isinstance(r, (list, tuple)) and len(r) >= 7)
    hc_html = ('<table class="zttable"><tr><td class="mut">股票</td>'
               '<td class="mut r">涨跌幅</td><td class="mut r">最大回撤</td>'
               '</tr>'
               + (hctrs or '<tr><td class="mut">暂无数据</td></tr>') + "</table>")

    # ---- 涨停天梯（行式表格，一行一只）----
    best = {}
    for g in d.get("tianti") or []:
        for s in g:
            if isinstance(s, (list, tuple)) and len(s) >= 12:
                cur = best.get(s[0])
                if cur is None or (s[2] or 0) > (cur[2] or 0):
                    best[s[0]] = s
    groups = {}
    for s in best.values():
        groups.setdefault(s[2], []).append(s)
    tt_parts = []
    for lb in sorted(groups, reverse=True):
        rows = sorted(groups[lb], key=lambda s: s[3] or 0)
        is_multi = isinstance(lb, int) and lb >= 2
        head = f"{lb} 连板" if is_multi else "首板"
        tcls = ("tier5" if lb >= 5 else "tier4" if lb == 4 else
                "tier3" if lb == 3 else "tier2" if lb == 2 else "tier1")
        trs = "".join(
            f'<tr><td class="tttime">{_hm(s[3])}</td>'
            f'<td class="ttname">{_stk(s[0], s[1])}</td>'
            f'<td class="ttlab">{_esc(str(s[11] or ""))}</td>'
            f'<td class="ttpl">{_esc(str(s[5] or ""))}</td></tr>'
            for s in rows)
        tt_parts.append(
            f'<div class="ttgroup"><div class="shead">'
            f'<span class="tierbadge {tcls}">{lb if is_multi else "首"}</span>'
            f'<b>{head}</b><span class="mut">{len(rows)} 只</span></div>'
            f'<table class="tttab">{trs}</table></div>')
    tt_date = d.get("tianti_date") or d["day"]
    tt_html = (
        f'<div class="ttdate">涨停天梯 · 数据日期 '
        f'<b>{_esc(str(tt_date))}</b>'
        + (f'<span class="ttstale">与页面日期 {d["day"]} 不一致，'
           f'以本日期为准</span>'
           if tt_date != d["day"] else "")
        + '</div>'
        + ("".join(tt_parts) or '<p class="mut">暂无数据</p>'))

    # ---- 龙虎榜动向（席位卡片，买卖分列）----
    lhb_parts = []
    for g in d.get("lhb") or []:
        def fmt(items, absolute=False):
            def amt(x):
                v = (x.get("Money") or 0) / 1e8
                return abs(v) if absolute else v
            return "".join(
                f'<div class="lhbrow">{_stk(x.get("Sto"), x.get("StoN"))} '
                f'<span class="amt">{amt(x):.2f}亿</span>'
                f'</div>'
                for x in (items or [])[:8])

        buy, sell = fmt(g.get("Buy")), fmt(g.get("Sell"), absolute=True)
        if buy or sell:
            lhb_parts.append(
                f'<div class="ghead">{_esc(str(g.get("BName") or ""))}</div>'
                f'<div class="lhbgrid">'
                f'<div class="lhbcol"><div class="mut" '
                f'style="margin-bottom:4px">买入</div>{buy or "—"}</div>'
                f'<div class="lhbcol"><div class="mut" '
                f'style="margin-bottom:4px">卖出</div>{sell or "—"}</div>'
                f'</div>')
    lhb_html = "".join(lhb_parts) or '<p class="mut">暂无数据</p>'

    # ---- 涨停原因（板块卡片）----
    zy_parts = []
    zy_html = '<p class="mut">暂无数据</p>'
    for sec in (d.get("ztyy") or {}).get("list") or []:
        sl = [s for s in (sec.get("StockList") or []) if len(s) >= 17]
        if not sl:
            continue
        rows = []
        for s in sl:
            concepts = "".join(
                f'<span class="concept">{_esc(c.strip())}</span>'
                for c in str(s[11] or "").replace("、", ",").split(",")
                if c.strip())
            rows.append(
                f'<div class="zyrow"><div class="tlrow">{_stk(s[0], s[1])} '
                f'<span class="tag up">{_esc(str(s[9] or ""))}</span>'
                f'{concepts}</div>'
                f'<div class="zyreason">{_esc(str(s[16] or ""))}</div></div>')
        zy_parts.append(
            f'<div class="zycard"><div class="zhead">'
            f'<span class="zname">{_esc(str(sec.get("ZSName") or ""))}</span>'
            f'<span class="zcnt">{len(sl)} 只涨停</span></div>'
            + "".join(rows) + "</div>")
        zy_html = ('<div class="zygrid">' + "".join(zy_parts) + "</div>"
               if zy_parts else '<p class="mut">暂无数据</p>')

    # ---- 指数分时图（腾讯分钟数据，SVG 手绘）----
    def _idx_pane(idd):
        mins, qt = idd.get("mins") or [], idd.get("qt") or []
        pts = []
        for row in mins:
            f = str(row).split()
            if len(f) >= 2:
                try:
                    pts.append((f[0], float(f[1])))
                except ValueError:
                    pass
        if not pts or len(qt) <= 4:
            return '<p class="mut">暂无数据</p>'
        try:
            pre, nowp = float(qt[4]), float(qt[3])
        except (TypeError, ValueError):
            pre, nowp = pts[0][1], pts[-1][1]

        def _x(hm):
            t = int(hm[:2]) * 60 + int(hm[2:]) - 570
            return t - 90 if t > 120 else t

        xs = [_x(hm) for hm, _ in pts]
        ys = [p for _, p in pts]
        hi0, lo0 = max(ys), min(ys)
        lo, hi = min(ys + [pre]), max(ys + [pre])
        pad = (hi - lo) * 0.1 or 1.0
        lo, hi = lo - pad, hi + pad
        W, H, PT, PB = 560, 190, 8, 18

        def X(x):
            return x / 240 * W

        def Y(v):
            return PT + (hi - v) / (hi - lo) * (H - PT - PB)

        line = " ".join(f"{X(x):.1f},{Y(v):.1f}" for x, v in zip(xs, ys))
        area = (f"{X(xs[0]):.1f},{H - PB} " + line +
                f" {X(xs[-1]):.1f},{H - PB}")
        chg = (nowp / pre - 1) * 100 if pre else 0
        cls = "up" if chg >= 0 else "dn"
        col = "#e0492f" if chg >= 0 else "#1e9e62"
        return (
            f'<div class="idxbig"><b class="{cls}">{nowp:.2f}</b>'
            f'<span class="{cls}">{chg:+.2f}%</span></div>'
            f'<svg viewBox="0 0 {W} {H}" style="width:100%;display:block">'
            f'<polygon points="{area}" fill="{col}" opacity="0.13"/>'
            f'<line x1="0" x2="{W}" y1="{Y(pre):.1f}" y2="{Y(pre):.1f}" '
            f'stroke="#8fa5bd" stroke-dasharray="4 4" stroke-width="1"/>'
            f'<polyline points="{line}" fill="none" stroke="{col}" '
            f'stroke-width="1.8"/>'
            f'<text x="0" y="{H - 4}" fill="#8fa5bd" font-size="11">09:30</text>'
            f'<text x="{W / 2 - 14}" y="{H - 4}" fill="#8fa5bd" '
            f'font-size="11">11:30</text>'
            f'<text x="{W - 30}" y="{H - 4}" fill="#8fa5bd" '
            f'font-size="11">15:00</text></svg>'
            f'<div class="capnote">昨收 {pre:.2f} · 最高 {hi0:.2f} · '
            f'最低 {lo0:.2f}（虚线为昨收）</div>')

    idx_html = _idx_pane(d.get("idx") or {})
    idxcy_html = _idx_pane(d.get("idxcy") or {})
    idxkc_html = _idx_pane(d.get("idxkc") or {})

    # ---- 日韩（Yahoo 5 分钟线）----
    def _spark(closes, pre, H=84):
        if not closes:
            return ""
        lo, hi = min(closes + [pre]), max(closes + [pre])
        pad = (hi - lo) * 0.1 or 1.0
        lo, hi = lo - pad, hi + pad
        W = 560
        n = max(len(closes) - 1, 1)

        def Y(v):
            return 4 + (hi - v) / (hi - lo) * (H - 8)

        line = " ".join(f"{i / n * W:.1f},{Y(v):.1f}"
                        for i, v in enumerate(closes))
        col = "#e0492f" if closes[-1] >= pre else "#1e9e62"
        return (f'<svg viewBox="0 0 {W} {H}" style="width:100%;display:block">'
                f'<line x1="0" x2="{W}" y1="{Y(pre):.1f}" y2="{Y(pre):.1f}" '
                f'stroke="#8fa5bd" stroke-dasharray="4 4" stroke-width="1"/>'
                f'<polyline points="{line}" fill="none" stroke="{col}" '
                f'stroke-width="1.6"/></svg>')

    ww = d.get("idxrh") or {}
    # ---- 韩国KOSPI（独立卡）----
    kp = ww.get("kospi") or {}
    if kp.get("price") and kp.get("pre"):
        price, pre = kp["price"], kp["pre"]
        closes = kp.get("closes") or []
        chg = (price / pre - 1) * 100
        cls = "up" if chg >= 0 else "dn"
        hi_s = f"{max(closes):,.2f}" if closes else "—"
        lo_s = f"{min(closes):,.2f}" if closes else "—"
        kospi_html = (
            f'<div class="idxbig"><b class="{cls}">{price:,.2f}</b>'
            f'<span class="{cls}">{chg:+.2f}%</span></div>'
            + _spark(closes, pre) +
            f'<div class="capnote">昨收 {pre:,.2f} · 最高 {hi_s} · '
            f'最低 {lo_s}（虚线为昨收；现货来自 Yahoo，国内暂无源）</div>')
    else:
        kospi_html = '<p class="mut">暂无数据（网络不通时为空）</p>'
    # ---- 外围期货（新浪 hf_，五格一块）----
    tiles = []
    for it in ww.get("items") or []:
        price, pre = it["price"], it["pre"]
        chg = (price / pre - 1) * 100 if pre else 0
        cls = "up" if chg >= 0 else "dn"
        tiles.append(
            f'<div class="wwtile"><div class="wwname">'
            f'{_esc(it["name"])}</div>'
            f'<div class="wwprice {cls}">{price:,.2f}</div>'
            f'<div class="wwchg {cls}">{chg:+.2f}%</div>'
            f'<div class="wwsub">昨收 {pre:,.2f}<br>'
            f'高 {it["hi"]:,.2f} · 低 {it["lo"]:,.2f}</div></div>')
    ww_html = ('<div class="wwgrid">' + "".join(tiles) + "</div>"
               if tiles else '<p class="mut">暂无数据</p>')

    # ---- 盘中异动标注图（上证分时 + 盘面亮点标注）----
    _mins = d.get("idx") or {}
    _rows = _mins.get("mins") or []
    _meta = _mins.get("qt") or []
    yidong_html = '<p class="mut">暂无数据</p>'
    if _rows and len(_meta) > 35:
        _pre = float(_meta[4])
        _pts = []
        for r in _rows:
            _sp = r.split()
            if len(_sp) >= 2:
                _pts.append((_sp[0], float(_sp[1])))
        _prices = [p for _, p in _pts]

        def _xof(hhmm):
            t = int(hhmm[:2]) * 60 + int(hhmm[2:]) - 570
            if t > 120:
                t -= 90
            return 8 + t / 240 * 544

        def _price_at(hhmm):
            best = _pts[0][1]
            for t, p in _pts:
                if t <= hhmm:
                    best = p
                else:
                    break
            return best

        _evs, _seen = [], set()
        for e in sorted(d.get("pmld") or [],
                        key=lambda x: x.get("TimeMin") or 0):
            if not e.get("TimeMin"):
                continue
            hhmm = time.strftime("%H%M",
                                 time.gmtime(e["TimeMin"] + 8 * 3600))
            if hhmm < "0925" or hhmm > "1500":
                continue
            lab = (e.get("ZSName") or e.get("TagName") or "").strip()
            if not lab or lab in _seen:
                continue
            _seen.add(lab)
            _evs.append((hhmm, lab, e.get("TagShuXing")))
        _evs = _evs[:16]
        lo = min(_prices + [_pre])
        hi = max(_prices + [_pre])
        padv = (hi - lo) * 0.08 or 1.0
        lo, hi = lo - padv, hi + padv
        Y0, Y1 = 64, 196

        def _yof(p):
            return Y0 + (hi - p) / (hi - lo) * (Y1 - Y0)

        is_up = _prices[-1] >= _pre
        colr = "#e03131" if is_up else "#2ea44f"
        path = "M " + " L ".join(
            f"{_xof(t):.0f} {_yof(p):.0f}" for t, p in _pts)
        pre_y = _yof(_pre)
        marks, levels = [], []
        for hhmm, lab, sx in _evs:
            x = _xof(hhmm)
            lvl = 0
            while lvl <= 2:
                while len(levels) <= lvl:
                    levels.append(-100)
                if x - levels[lvl] >= 52:
                    break
                lvl += 1
            if lvl > 2:
                continue
            levels[lvl] = x
            ly = 16 + lvl * 18
            wch = len(lab) * 13 + 12
            cx = min(max(x, wch / 2 + 2), 560 - wch / 2 - 2)
            py = _yof(_price_at(hhmm))
            if sx == 2:
                bg, fg = "rgba(224,49,49,.28)", "#ffb3b3"
            elif sx == 0:
                bg, fg = "rgba(46,160,90,.30)", "#a9dfbf"
            else:
                bg, fg = "rgba(255,255,255,.16)", "#dbe4f0"
            marks.append(
                f'<line x1="{x:.0f}" y1="{ly + 4}" x2="{x:.0f}" '
                f'y2="{py:.0f}" stroke="{fg}" stroke-width="1" '
                f'opacity=".65"/>'
                f'<circle cx="{x:.0f}" cy="{py:.0f}" r="2.4" fill="{fg}"/>'
                f'<rect x="{cx - wch / 2:.0f}" y="{ly - 11}" width="{wch}" '
                f'height="15" rx="4" fill="{bg}"/>'
                f'<text x="{cx:.0f}" y="{ly}" font-size="11.5" '
                f'font-weight="700" fill="{fg}" '
                f'text-anchor="middle">{_esc(lab)}</text>')
        chg = (_prices[-1] / _pre - 1) * 100
        lcls = "up" if is_up else "dn"
        yidong_html = (
            f'<div class="idxbig"><b class="{lcls}">{_prices[-1]:,.2f}</b>'
            f'<span class="{lcls}">{chg:+.2f}%</span>'
            f'<span class="mut" style="font-size:12px">上证 · 标注来自'
            f'开盘啦盘面亮点（板块异动）</span></div>'
            f'<svg viewBox="0 0 560 214" style="width:100%;height:auto;'
            f'display:block">'
            f'<line x1="8" y1="{pre_y:.0f}" x2="552" y2="{pre_y:.0f}" '
            f'stroke="#5b7a99" stroke-width="1" stroke-dasharray="4 4"/>'
            f'<path d="{path}" fill="none" stroke="{colr}" '
            f'stroke-width="1.6"/>'
            + "".join(marks) +
            f'<text x="8" y="210" font-size="10" fill="#5b7a99">09:30</text>'
            f'<text x="268" y="210" font-size="10" fill="#5b7a99">'
            f'11:30 / 13:00</text>'
            f'<text x="528" y="210" font-size="10" fill="#5b7a99">15:00</text>'
            f'</svg>')

    return {"mood": mood_html, "plate": plate_html, "zt": zt_html,
            "plateall": plateall_html, "idx": idx_html, "idxcy": idxcy_html,
            "idxkc": idxkc_html, "kospi": kospi_html, "ww": ww_html,
            "yidong": yidong_html,
            "dt": dt_html, "zb": zb_html, "ld": ld_html, "hc": hc_html,
            "tt": tt_html, "lhb": lhb_html, "zy": zy_html,
            "t": d["t"], "day": d["day"]}


def _disabled_page(name):
    return f"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8"><title>模块已关闭</title>
<style>body{{background:#0d1526 url('/wallpaper.jpg') no-repeat center center
fixed;background-size:cover;font-family:sans-serif}}
.box{{max-width:520px;margin:18vh auto 0;background:rgba(255,255,255,.95);
border-radius:16px;padding:34px 30px;text-align:center;
box-shadow:0 12px 36px rgba(0,0,0,.4)}}
.box h2{{margin:0 0 10px;font-size:21px;color:#1c2b3a}}
.box p{{color:#5a6a7d;line-height:1.7}}
.box a{{display:inline-block;margin:8px 6px 0;background:#2f6fb3;
color:#fff;padding:9px 20px;border-radius:999px;text-decoration:none;
font-weight:600}}</style></head>
<body><div class="box"><h2>「{name}」模块已关闭</h2>
<p>入口已全部隐藏。想恢复的话，去设置里把这个模块重新打开。</p>
<a href="/home">🏠 回主页</a><a href="/settings">⚙ 去设置</a>
</div></body></html>"""


def _secnav(active):
    _s = _load_settings()
    items = [("home", "/home", "🏠 主页"),
             ("report", "/report", "📈 报告列表"),
             ("kpl", "/kpl", "📊 开盘啦"),
             ("news", "/news", "📰 快讯"),
             ("zt", "/zt", "🔥 涨停复盘"),
             ("top", "/top", "🏆 排行TOP"),
             ("hot", "/hot", "🔥 股票热榜"),
             ("art", "/art", "📰 热门文章"),
             ("favs", "/favs", "⭐ 收藏夹"),
             ("zsxq", "/zsxq", "🪐 星球投研"),
             ("settings", "/settings", "⚙ 设置")]
    items = [it for it in items
             if not (it[0] == "kpl" and not _s.get("kpl_enabled", True))
             and not (it[0] == "news"
                      and not _s.get("news_enabled", True))
             and not (it[0] == "zt" and not _s.get("zt_enabled", True))
             and not (it[0] == "top"
                      and not _s.get("top_enabled", True))
             and not (it[0] == "zsxq"
                      and not _s.get("zsxq_enabled", True))
             and not (it[0] == "hot"
                      and not _s.get("hot_enabled", True))
             and not (it[0] == "art"
                      and not _s.get("art_enabled", True))]
    links = "".join(
        '<a href="#" class="%s" onclick="goNav(\'%s\');return false">%s</a>'
        % ("on" if key == active else "", url, label)
        for key, url, label in items)
    return '<div class="secnav">' + links + "</div>"


# ---------------- 东财多路径取数（v32）----------------
_EM_STATUS = {}
_EM_STICKY = {}


def _em_open(url, kind, timeout):
    req = urllib.request.Request(
        url, headers={"User-Agent": "Mozilla/5.0",
                      "Referer": "https://quote.eastmoney.com/"})
    if kind == "direct":
        op = urllib.request.build_opener(
            urllib.request.ProxyHandler({}))
        return op.open(req, timeout=timeout)
    return urllib.request.urlopen(req, timeout=timeout)


def _em_get_json(url_tpl, tag, timeout=12):
    """东财接口多路径取数：直连/系统代理 × 主机轮试，成功路径粘性
    记忆；返回 (json, via)，全失败返回 (None, err)。他 Mac 上单条
    路径曾被挡（2026-11-07 排行页无数据），故多路兜底＋状态可见。"""
    if "{host}" in url_tpl:
        hosts = ["82.push2.eastmoney.com", "push2.eastmoney.com"]
    else:
        hosts = [""]
    order = []
    sticky = _EM_STICKY.get(tag)
    if sticky:
        order.append(sticky)
    for k in ("direct", "proxy"):
        for h in hosts:
            if (k, h) != sticky:
                order.append((k, h))
    err = ""
    for kind, host in order:
        url = url_tpl.replace("{host}", host) if host else url_tpl
        try:
            with _em_open(url, kind, timeout) as r:
                raw = r.read().decode("utf-8", "replace")
            dd = json.loads(raw)
            if isinstance(dd, dict) and dd.get("data"):
                _EM_STICKY[tag] = (kind, host)
                via = ("直连" if kind == "direct" else "代理")
                if host:
                    via += "·" + host.split(".")[0]
                _EM_STATUS[tag] = via
                return dd, via
            err = "返回无数据"
        except Exception as exc:
            err = f"{type(exc).__name__}: {exc}"[:80]
    _EM_STATUS[tag] = "失败：" + err
    return None, err


def _sina_top(sort_key):
    """新浪全市场排行备源（东财全路径不通时兜底；涨幅口径偶有
    个别错值，页面会标注备源）。sort_key: amount/changepercent。"""
    rows = []
    for page in (1, 2, 3):
        u = ("http://vip.stock.finance.sina.com.cn/quotes_service/"
             "api/json_v2.php/Market_Center.getHQNodeData"
             f"?page={page}&num=100&sort={sort_key}&asc=0&node=hs_a")
        req = urllib.request.Request(
            u, headers={"User-Agent": "Mozilla/5.0",
                        "Referer": "https://finance.sina.com.cn/"})
        try:
            with _open_direct(req, timeout=15) as r:
                arr = json.loads(r.read().decode("gbk", "replace"))
        except Exception:
            break
        if not isinstance(arr, list) or not arr:
            break
        for x in arr:
            try:
                hi = float(x.get("high") or 0)
                lo = float(x.get("low") or 0)
                st = float(x.get("settlement") or 0)
                rows.append({
                    "f12": x.get("code"), "f14": x.get("name"),
                    "f2": float(x.get("trade") or 0),
                    "f3": float(x.get("changepercent") or 0),
                    "f6": float(x.get("amount") or 0),
                    "f7": ((hi - lo) / st * 100) if st else 0,
                    "f8": float(x.get("turnoverratio") or 0),
                    "f9": float(x.get("per") or 0),
                    "f10": 0, "f22": 0, "f100": "",
                    "f20": float(x.get("mktcap") or 0) * 1e4,
                    "f21": float(x.get("nmc") or 0) * 1e4})
            except Exception:
                continue
        if len(arr) < 100:
            break
    return rows[:300]


# ---------------- 涨停复盘页（/zt）：韭研式三块 ----------------
_ZT_CACHE = {}


def _zt_lb_label(tj, lbc=0):
    """东财池 zttj/lbc → 卡片连板文案（首板/X连板/X天Y板）。"""
    tj = tj or {}
    days, ct = tj.get("days") or 0, tj.get("ct") or 0
    if days and ct:
        if ct == 1:
            return "首板"
        if days == ct:
            return f"{ct}连板"
        return f"{days}天{ct}板"
    if (lbc or 0) >= 2:
        return f"{lbc}连板"
    return "首板"


def _fbt_epoch(day, fbt):
    try:
        v = int(fbt or 0)
        base = datetime.strptime(day, "%Y-%m-%d").replace(
            tzinfo=LOCAL_TZ)
        return int(base.replace(hour=v // 10000,
                                minute=v // 100 % 100,
                                second=v % 100).timestamp())
    except Exception:
        return 0


def _em_zt_to_ztyy(pool, day):
    """东财涨停池行 → 开盘啦涨停原因同形结构（供人气卡名单复用渲染）。
    盘中开盘啦名单类接口只发上一交易日，今日名单靠东财池实时补。"""
    secs, order = {}, []
    for r in pool or []:
        plate = str(r.get("hybk") or "其他")
        if plate not in secs:
            secs[plate] = []
            order.append(plate)
        secs[plate].append([
            str(r.get("c") or ""), str(r.get("n") or ""), None, None,
            None, None, _fbt_epoch(day, r.get("fbt")),
            None, r.get("fund") or 0,
            _zt_lb_label(r.get("zttj"), r.get("lbc") or 0)])
    return {"list": [{"ZSName": k, "StockList": secs[k]} for k in order]}


def _fm_bucket_counts(rows):
    """全市场快照行 → 人气卡 11 档分布（与 _kpl_buckets 同形，剔 ST）。"""
    spec = [("zt", "涨停", "#a61e1e"), ("gt7", ">7%", "#c22f2f"),
            ("b75", "7~5%", "#d64545"), ("b52", "5~2%", "#e0655f"),
            ("b20", "2~0%", "#e88a84"), ("flat", "平", "#8d99a8"),
            ("d02", "0~2%", "#7fb98a"), ("d25", "2~5%", "#4da763"),
            ("d57", "5~7%", "#2f9257"), ("d7", "7%<", "#1e7d46"),
            ("dt", "跌停", "#145c34")]
    cnt = {k: 0 for k, _, _ in spec}
    for r in rows or []:
        if "ST" in str(r.get("name") or "").upper():
            continue
        cp = r.get("cp")
        if isinstance(cp, (int, float)):
            cnt[_fm_bucket_key(cp, str(r.get("code") or ""))] += 1
    return [(lab, cnt[k], col) for k, lab, col in spec]


def _em_ztpool(day):
    tpl = ("https://push2ex.eastmoney.com/getTopicZTPool"
           "?ut=7eea3edcaed734bea9cbfc24409ed989&dpt=wz.ztzt&Pageindex=0"
           "&pagesize=200&sort=fbt:asc&date=" + day.replace("-", ""))
    dd, _via = _em_get_json(tpl, "ztpool")
    if not dd:
        return []
    return ((dd.get("data") or {}).get("pool")) or []



def _zt_hhmmss(v):
    v = int(v or 0)
    return f"{v // 10000:02d}:{v // 100 % 100:02d}:{v % 100:02d}"


def _zt_data(day):
    ts = time.time()
    c = _ZT_CACHE.get(day)
    if c and ts - c[0] < 120:
        return c[1]

    def _try(fn):
        try:
            return fn()
        except Exception:
            return None

    zt = _try(lambda: _em_ztpool(day)) or []
    dt = _try(lambda: _em_dtpool(day)) or []
    tt = _try(lambda: _kpl_post(
        "apphwhq", "GetZhangTingTianTi_W47", "FuPanLa",
        {"Red": "0", "Date": day}, ver="6.2.20.2", apiv="w47")) or {}
    zy = _try(lambda: _kpl_post(
        "apphis", "GetPlateInfo_w38", "HisLimitResumption",
        {"st": "100", "Index": "0", "Date": day, "Red": "0"},
        ver="6.2.20.2", apiv="w47")) or {}
    tmap = {}
    for g in (tt.get("StockList") or []):
        if isinstance(g, list):
            for row in g:
                if isinstance(row, list) and len(row) > 11:
                    tmap[row[0]] = {"plate": row[5], "label": row[11]}
    zmap = {}
    for p in (zy.get("list") or []):
        pname = p.get("ZSName") or ""
        for s in (p.get("StockList") or []):
            if isinstance(s, list) and len(s) > 17:
                zmap[s[0]] = {"plate": pname, "kw": s[11],
                              "reason": s[17]}
    stocks = []
    for r in zt:
        code = r.get("c") or ""
        z = zmap.get(code) or {}
        t = tmap.get(code) or {}
        tj = r.get("zttj") or {}
        lbc = r.get("lbc") or 0
        if tj.get("days") and tj.get("ct"):
            if tj["days"] != tj["ct"]:
                label = f"{tj['days']}天{tj['ct']}板"
            elif tj["ct"] >= 2:
                label = f"{tj['ct']}天{tj['ct']}板"
            else:
                label = "1"
        elif lbc >= 2:
            label = f"{lbc}连板"
        else:
            label = "1"
        stocks.append({
            "code": code, "name": r.get("n") or "",
            "mkt": "SH" if r.get("m") == 1 else "SZ",
            "label": label, "lbc": lbc,
            "time": _zt_hhmmss(r.get("lbt")), "fbt": r.get("fbt") or 0,
            "ltsz": (r.get("ltsz") or 0) / 1e8,
            "amount": (r.get("amount") or 0) / 1e8,
            "fund": (r.get("fund") or 0) / 1e8,
            "zbc": r.get("zbc") or 0, "hs": r.get("hs") or 0,
            "plate": z.get("plate") or t.get("plate")
                     or r.get("hybk") or "其他",
            "kw": z.get("kw") or "", "reason": z.get("reason") or "",
            "yizi": (r.get("fbt") or 999999) <= 92505
                    and (r.get("zbc") or 0) == 0})
    groups = {}
    for s in stocks:
        groups.setdefault(s["plate"], []).append(s)
    glist = sorted(groups.items(),
                   key=lambda kv: (kv[0] == "其他", -len(kv[1]),
                                   -max(x["lbc"] for x in kv[1])))
    for _, ss in glist:
        ss.sort(key=lambda x: (-x["lbc"], x["time"]))
    dts = [{"code": r.get("c") or "", "name": r.get("n") or "",
            "mkt": "SH" if r.get("m") == 1 else "SZ",
            "fund": (r.get("fund") or 0) / 1e8,
            "amount": (r.get("amount") or 0) / 1e8,
            "ltsz": (r.get("ltsz") or 0) / 1e8,
            "days": r.get("days") or 1, "oc": r.get("oc") or 0,
            "lbt": r.get("lbt") or 0, "hybk": r.get("hybk") or "",
            "yizi": (r.get("lbt") or 999999) <= 92505
                    and (r.get("oc") or 0) == 0}
           for r in dt]
    data = {"day": day, "groups": glist, "stocks": stocks,
            "dts": dts, "zt_n": len(stocks), "dt_n": len(dts)}
    _ZT_CACHE[day] = (ts, data)
    return data


def _zt_shift(day, n):
    d = datetime.strptime(day, "%Y-%m-%d") + timedelta(days=n)
    while d.weekday() >= 5:
        d += timedelta(days=1 if n > 0 else -1)
    return f"{d:%Y-%m-%d}"


_ZT_CSS = """
.ztbar{display:flex;align-items:center;gap:10px;flex-wrap:wrap;
  margin:4px 0 12px}
.ztbar .dt{font-size:19px;font-weight:800;color:#1f3a5f}
.ztbar .navb,.ztbar .rfb{background:#fff;border:1px solid #c9d6e8;
  border-radius:8px;padding:5px 12px;font-size:14px;cursor:pointer;
  color:#1f3a5f}
.ztbar .cnt{color:#5b6b82;font-size:13.5px}
.zttabs{display:flex;gap:8px;margin-bottom:12px}
.ztab{border:1px solid #c9d6e8;background:#fff;color:#1f3a5f;
  border-radius:999px;padding:6px 18px;font-size:15px;cursor:pointer}
.ztab.on{background:#2f5597;border-color:#2f5597;color:#fff;
  font-weight:700}
table.ztt{width:100%;border-collapse:collapse;font-size:14px;
  background:#fff}
table.ztt th{background:#2f5597;color:#fff;padding:7px 8px;
  text-align:right;white-space:nowrap}
table.ztt th:first-child,table.ztt th:nth-child(2),
table.ztt th:nth-child(3){text-align:left}
table.ztt td{padding:6px 8px;border-bottom:1px solid #e3eaf4;
  text-align:right;white-space:nowrap}
table.ztt td:first-child,table.ztt td:nth-child(2),
table.ztt td:nth-child(3){text-align:left}
table.ztt tr.grp td{background:#4472c4;color:#fff;font-weight:800;
  font-size:15px;text-align:left}
table.ztt tr.grp td span{opacity:.75;font-weight:600}
table.ztt .lb{color:#c00000;font-weight:800}
table.ztt .kw{text-align:left;white-space:normal;color:#374151;
  min-width:220px}
table.ztt a{color:#1d4ed8;text-decoration:none;font-weight:600}
.zth{font-size:16.5px;font-weight:800;color:#1f3a5f;margin:16px 0 8px}
.zth:first-child{margin-top:2px}
.prow{padding:8px 2px;border-bottom:1px solid #e3eaf4;font-size:14px}
.prow .prs{color:#5b6b82;font-size:13px;line-height:1.55;margin-top:2px}
.ztpane{display:none}
.ztpane.on{display:block}
.ztnote{color:#7286a0;font-size:12.5px;margin-top:10px}
"""


def render_zt(day, data):
    _st = _load_settings()
    zt_auto = bool(_st.get("zt_auto", False))
    zt_sec = int(_st.get("zt_interval_sec", 300) or 300)
    prev_d, next_d = _zt_shift(day, -1), _zt_shift(day, 1)
    bar = (
        '<div class="ztbar">'
        f'<button class="navb" onclick="goNav(\'/zt?d={prev_d}\')">'
        '‹ 前一天</button>'
        f'<span class="dt">涨停复盘 · {day}</span>'
        f'<button class="navb" onclick="goNav(\'/zt?d={next_d}\')">'
        '后一天 ›</button>'
        f'<span class="cnt">涨停 {data["zt_n"]} 家 · '
        f'跌停 {data["dt_n"]} 家 · 数据：东方财富涨停池＋开盘啦 · '
        f'涨停池路径：{_EM_STATUS.get("ztpool", "")}</span>'
        '<button class="rfb" onclick="ztAuto()">'
        f'自动刷新：{"开" if zt_auto else "关"}</button>'
        '<button class="rfb" onclick="location.reload()">'
        '↻ 刷新</button></div>')
    tabs = (
        '<div class="zttabs">'
        '<button class="ztab on" data-p="p1">涨停简图</button>'
        '<button class="ztab" data-p="p2">全部异动解析</button>'
        '<button class="ztab" data-p="p3">一字异动解析</button></div>')

    def srow(s, extra=""):
        return (
            f'<tr><td class="lb">{_esc(s["label"])}</td>'
            f'<td>{s["code"]}.{s["mkt"]}</td>'
            f'<td><a href="/jump?code={s["code"]}">'
            f'{_esc(s["name"])}</a></td>'
            f'<td>{s["time"]}</td>'
            f'<td>{s["ltsz"]:.1f}</td><td>{s["amount"]:.1f}</td>'
            f'{extra}<td class="kw">{_esc(s["kw"])}</td></tr>')

    hd = ('<tr><th>板数</th><th>代码</th><th>个股</th><th>涨停时间</th>'
          '<th>流通市值(亿)</th><th>成交额(亿)</th>'
          '<th style="text-align:left">涨停关键词</th></tr>')
    rows = []
    for plate, ss in data["groups"]:
        rows.append(f'<tr class="grp"><td colspan="7">'
                    f'{_esc(plate)}<span>*{len(ss)}</span></td></tr>')
        rows += [srow(s) for s in ss]
    p1 = ('<div class="ztpane on" id="p1"><table class="ztt">' + hd
          + "".join(rows) + '</table>'
          '<div class="ztnote">板数＝近N天涨停统计（东财口径）；'
          '涨停时间＝最后封板时间；关键词与分组来自开盘啦涨停原因。'
          '</div></div>')

    parts = ['<div class="ztpane" id="p2">']
    parts.append('<div class="zth">🔴 涨停解析</div>')
    for plate, ss in data["groups"]:
        parts.append(f'<div class="zth" style="font-size:15px">'
                     f'{_esc(plate)}（{len(ss)}）</div>')
        for s in ss:
            rs = re.sub(r"\s+", " ", s["reason"] or "").strip()
            if len(rs) > 130:
                rs = rs[:130] + "…"
            parts.append(
                f'<div class="prow"><a href="/jump?code={s["code"]}">'
                f'<b>{_esc(s["name"])}</b></a> {s["code"]} · '
                f'{_esc(s["label"])} · 封单 {s["fund"]:.2f} 亿 · '
                f'换手 {s["hs"]:.1f}% · 炸板 {s["zbc"]} 次'
                + (f'<div class="prs">{_esc(rs)}</div>' if rs else "")
                + '</div>')
    parts.append('<div class="zth">🟢 跌停解析</div>')
    if data["dts"]:
        parts.append('<table class="ztt"><tr><th>代码</th><th>个股</th>'
                     '<th>封单(亿)</th><th>成交额(亿)</th>'
                     '<th>流通市值(亿)</th><th>连跌</th>'
                     '<th style="text-align:left">行业</th></tr>')
        for r in data["dts"]:
            parts.append(
                f'<tr><td>{r["code"]}.{r["mkt"]}</td>'
                f'<td><a href="/jump?code={r["code"]}">'
                f'{_esc(r["name"])}</a></td>'
                f'<td>{r["fund"]:.2f}</td><td>{r["amount"]:.1f}</td>'
                f'<td>{r["ltsz"]:.1f}</td><td>{r["days"]}天</td>'
                f'<td class="kw">{_esc(r["hybk"])}</td></tr>')
        parts.append('</table>')
    else:
        parts.append('<div class="prow">无跌停</div>')
    parts.append('<div class="ztnote">涨停/跌停为全量；'
                 '未封板的大幅异动个股暂不在此页。</div></div>')
    p2 = "".join(parts)

    yz = [s for s in data["stocks"] if s["yizi"]]
    yzd = [r for r in data["dts"] if r["yizi"]]
    parts = ['<div class="ztpane" id="p3">',
             '<div class="zth">🔴 一字涨停'
             f'（{len(yz)}）</div>']
    if yz:
        parts.append('<table class="ztt">' + hd.replace(
            "涨停关键词", "封单(亿)") + "")
        for s in yz:
            parts.append(srow(s, f'<td>{s["fund"]:.2f}</td>').replace(
                f'<td class="kw">{_esc(s["kw"])}</td>', ""))
        parts.append('</table>')
    else:
        parts.append('<div class="prow">无一字涨停</div>')
    parts.append(f'<div class="zth">🟢 一字跌停（{len(yzd)}）</div>')
    if yzd:
        for r in yzd:
            parts.append(
                f'<div class="prow"><a href="/jump?code={r["code"]}">'
                f'<b>{_esc(r["name"])}</b></a> {r["code"]} · '
                f'封单 {r["fund"]:.2f} 亿 · {_esc(r["hybk"])}</div>')
    else:
        parts.append('<div class="prow">无一字跌停</div>')
    parts.append('<div class="ztnote">一字口径：集合竞价封板'
                 '（09:25）且全天未开板。</div></div>')
    p3 = "".join(parts)

    js = ("<script>document.querySelectorAll('.ztab').forEach("
          "function(b){b.addEventListener('click',function(){"
          "document.querySelectorAll('.ztab').forEach(function(x){"
          "x.classList.remove('on')});b.classList.add('on');"
          "document.querySelectorAll('.ztpane').forEach(function(x){"
          "x.classList.remove('on')});"
          "document.getElementById(b.dataset.p).classList.add('on');"
          "})});"
          f"var _zau={'true' if zt_auto else 'false'};"
          f"var _zsec={zt_sec};"
          "function ztAuto(){"
          "fetch('/settings/set?zt_auto='+(_zau?'0':'1'))"
          ".then(function(){location.reload()})}"
          "if(_zau){setInterval(function(){location.reload()},"
          "_zsec*1000)}</script>")
    warn = ""
    if not data["zt_n"]:
        warn = ('<div style="background:#fef2f2;border:1px solid '
                '#f5c2c2;border-radius:10px;padding:10px 14px;'
                'margin-bottom:12px;color:#991b1b;font-size:14px">'
                '⚠ 没拉到这一天的涨停数据（多条网络路径都没通），'
                '点「↻ 刷新」重试；若反复出现把这行截图发我——'
                f'涨停池路径状态：{_esc(_EM_STATUS.get("ztpool", ""))}'
                '</div>')
    inner = ("<style>body{background:#160f0d url('/ztbg.jpg') "
             "center/cover fixed no-repeat}"
             ".card{background:rgba(255,255,255,.95)}</style>"
             + f"<style>{_ZT_CSS}</style>" + bar + warn + tabs
             + p1 + p2 + p3 + js)
    return _page(f"涨停复盘 · {day}", "", "", inner)



# ---------------- TOP300 排行页（/top）：东财口径 ----------------
_TOP_CACHE = {"ts": 0, "amt": None, "chg": None, "src": ""}


def _em_clist(fid):
    rows = []
    for pn in (1, 2, 3):
        tpl = ("https://{host}/api/qt/clist/get"
               f"?pn={pn}&pz=100&po=1&np=1&fltt=2&invt=2&fid={fid}"
               "&fs=m:0+t:6,m:0+t:80,m:1+t:2,m:1+t:23"
               "&fields=f2,f3,f6,f7,f8,f9,f10,f12,f14,f20,f21,f22,f100")
        dd, _via = _em_get_json(tpl, "clist")
        if not dd:
            break
        diff = ((dd.get("data") or {}).get("diff")) or []
        rows += [x for x in diff if isinstance(x, dict)]
        if len(diff) < 100:
            break
    return rows[:300]



def _top_data():
    if time.time() - _TOP_CACHE["ts"] < 60 and _TOP_CACHE["amt"]:
        return (_TOP_CACHE["amt"], _TOP_CACHE["chg"],
                _TOP_CACHE.get("src", ""))

    def _try(fn):
        try:
            return fn()
        except Exception:
            return []

    amt = _try(lambda: _em_clist("f6"))
    chg = _try(lambda: _em_clist("f3"))
    src = "东方财富"
    if not amt:
        amt = _try(lambda: _sina_top("amount"))
        chg = _try(lambda: _sina_top("changepercent"))
        src = "新浪备源（东财暂不可达）" if amt else ""
    if amt:
        _TOP_CACHE.update(ts=time.time(), amt=amt, chg=chg, src=src)
    return amt, chg, src



_TOP_CSS = """
body{background:#101623 url('/topbg.jpg') center/cover fixed
  no-repeat}
.card{background:rgba(255,255,255,.95)}
table.ztt td.up{color:#c0392b;font-weight:800}
table.ztt td.dn{color:#1e8449;font-weight:800}
.zfilt{margin:0 0 10px;font-size:14px;color:#374151}
.zfilt label{margin-left:12px;cursor:pointer}
"""



# ---------------- 东财热度排行（股吧人气榜，官方深度 100） ----------------
_HOT_CACHE = {"ts": 0, "rows": None}


def _em_hot_rank():
    """东方财富股吧人气榜（官方榜单共 100 名）。"""
    payload = {"appId": "appId01",
               "globalId": "786e4c21-70dc-435a-93bb-38b2e16ad630",
               "marketType": "", "pageNo": 1, "pageSize": 100}
    req = urllib.request.Request(
        "https://emappdata.eastmoney.com/stockrank/getAllCurrentList",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json",
                 "User-Agent": "Mozilla/5.0"})
    with _open_direct(req, timeout=20) as r:
        d = json.loads(r.read().decode("utf-8"))
    rows = []
    for it in d.get("data") or []:
        sc = it.get("sc") or ""
        if len(sc) > 2:
            rows.append({"rk": it.get("rk") or 0, "mkt": sc[:2],
                         "code": sc[2:], "rc": it.get("rc") or 0})
    rows.sort(key=lambda x: x["rk"])
    return rows


def _hot_quotes(rows):
    """行情：东财 ulist 主路，腾讯批量备路。返回 {code: {name,price,chg}}。"""
    out = {}
    secids = ",".join(("0." if r["mkt"] == "SZ" else "1.") + r["code"]
                      for r in rows)
    if secids:
        data, _via = _em_get_json(
            "https://{host}/api/qt/ulist.np/get?"
            "ut=f057cbcbce2a86e2866ab8877db1d059&fltt=2&invt=2"
            "&fields=f2,f3,f12,f14&secids=" + secids, "hotq")
        if data:
            for it in ((data.get("data") or {}).get("diff") or []):
                out[str(it.get("f12"))] = {
                    "name": it.get("f14") or "",
                    "price": it.get("f2"), "chg": it.get("f3")}
    miss = [r for r in rows if r["code"] not in out]
    for i in range(0, len(miss), 60):
        chunk = miss[i:i + 60]
        qs = ",".join(
            ("bj" if r["mkt"] == "BJ" else
             "sh" if r["mkt"] == "SH" else "sz") + r["code"]
            for r in chunk)
        try:
            req = urllib.request.Request(
                "https://qt.gtimg.cn/q=" + qs,
                headers={"User-Agent": "Mozilla/5.0"})
            with _open_direct(req, timeout=15) as resp:
                txt = resp.read().decode("gbk", "ignore")
            for line in txt.split(";"):
                f = line.split("~")
                if len(f) > 32:
                    try:
                        out[f[2]] = {"name": f[1],
                                     "price": float(f[3] or 0) or None,
                                     "chg": float(f[32] or 0)}
                    except Exception:
                        pass
        except Exception:
            pass
    return out


def _hot_data(fresh=False):
    now = time.time()
    if (not fresh and _HOT_CACHE["rows"] is not None
            and now - _HOT_CACHE["ts"] < 60):
        return _HOT_CACHE["rows"]
    rows = _em_hot_rank()
    q = _hot_quotes(rows)
    for r in rows:
        r.update(q.get(r["code"]) or {})
    _HOT_CACHE.update(ts=now, rows=rows)
    return rows


def _fmt_wan(v):
    try:
        v = float(v)
    except Exception:
        return "—"
    if abs(v) >= 10000:
        return f"{v / 10000:.1f}万"
    return f"{v:.0f}"


def _ths_hot():
    """同花顺热榜（小时榜，官方深度 100）：热度值＋上榜分析。"""
    req = urllib.request.Request(
        "https://dq.10jqka.com.cn/fuyao/hot_list_data/out/hot_list/v1/"
        "stock?stock_type=a&type=hour&list_type=normal",
        headers={"User-Agent": "Mozilla/5.0"})
    with _open_direct(req, timeout=20) as r:
        d = json.loads(r.read().decode("utf-8"))
    rows = []
    for i, it in enumerate(
            (d.get("data") or {}).get("stock_list") or []):
        code = it.get("code") or ""
        mkt = ("SH" if code[:1] in "69" else
               "BJ" if code[:1] in "48" or code.startswith("920") else "SZ")
        rows.append({"rk": i + 1, "mkt": mkt, "code": code,
                     "name": it.get("name") or "",
                     "hot": it.get("rate"),
                     "chg": it.get("rise_and_fall"),
                     "analyse": (it.get("analyse") or "")[:110]})
    q = _hot_quotes(rows)
    for r in rows:
        qq = q.get(r["code"]) or {}
        r["price"] = qq.get("price")
        if not r["name"]:
            r["name"] = qq.get("name") or ""
    return rows


_HOT_TABS = [("em", "东财人气榜"), ("xq", "雪球热榜"),
             ("ths", "同花顺热榜")]


def _hot_tabs(src):
    return ('<div style="padding:12px 22px 0;display:flex;gap:8px;'
            'flex-wrap:wrap">'
            + "".join(
                f'<button onclick="goNav(\'/hot?src={k}\')" '
                f'style="font-size:14px;padding:6px 16px;'
                f'border:1.5px solid #c8d2dd;border-radius:18px;'
                f'cursor:pointer;color:#33506e;'
                f'{"background:#1f3a5f;color:#fff;border-color:#1f3a5f;font-weight:bold" if k == src else "background:#fff"}">'
                f"{n}</button>" for k, n in _HOT_TABS)
            + "</div>")


def render_hot(fresh=False, src="em"):
    if src == "ths":
        return _render_hot_ths(fresh)
    if src == "xq":
        return _render_hot_xq(fresh)
    try:
        rows = _hot_data(fresh)
        err = ""
    except Exception as ex:
        rows, err = [], f"热度榜取数失败：{ex}"
    now_s = time.strftime("%H:%M:%S", time.localtime())
    trs = []
    for r in rows:
        chg = r.get("chg")
        price = r.get("price")
        if isinstance(chg, (int, float)):
            cc = "#c0392b" if chg > 0 else "#1e8449" if chg < 0 else "#666"
            chg_s = (f'<span style="color:{cc};font-weight:700">'
                     f"{chg:+.2f}%</span>")
            amt_s = (f"{price * chg / 100:+.2f}"
                     if isinstance(price, (int, float)) else "—")
        else:
            chg_s, amt_s = "—", "—"
        price_s = (f"{price:.2f}"
                   if isinstance(price, (int, float)) else "—")
        rc = r.get("rc") or 0
        if rc > 0:
            rc_s = (f'<span style="color:#c0392b;font-weight:700">'
                    f"▲{rc}</span>")
        elif rc < 0:
            rc_s = (f'<span style="color:#1e8449;font-weight:700">'
                    f"▼{abs(rc)}</span>")
        else:
            rc_s = '<span style="color:#999">—</span>'
        medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(r["rk"], "")
        trs.append(
            f'<tr data-s="{r["code"]}{_esc(r.get("name") or "")}">'
            f'<td style="padding:7px 8px;text-align:center;'
            f'font-weight:700">{medal}{r["rk"]}</td>'
            f'<td style="padding:7px 8px">{r["code"]}</td>'
            f'<td style="padding:7px 8px"><a class="stk" '
            f'href="/jump?code={r["code"]}" '
            f'style="color:#1f3a5f;font-weight:600;text-decoration:none">'
            f'{_esc(r.get("name") or "—")}</a></td>'
            f'<td style="padding:7px 8px;text-align:right">{price_s}</td>'
            f'<td style="padding:7px 8px;text-align:right">{amt_s}</td>'
            f'<td style="padding:7px 8px;text-align:right">{chg_s}</td>'
            f'<td style="padding:7px 8px;text-align:center">{rc_s}</td>'
            "</tr>")
    body_rows = "".join(trs) or (
        '<tr><td colspan="7" style="text-align:center;color:#888;'
        'padding:18px">暂无数据</td></tr>')
    inner = (
        _hot_tabs("em")
        + '<div style="padding:14px 22px 4px;display:flex;gap:10px;'
          'align-items:center;flex-wrap:wrap">'
          '<span style="color:#5a6b7f;font-size:13.5px">数据来源：'
          '东方财富股吧人气榜（官方榜单共 100 名）· 更新 '
        + now_s + '</span>'
          '<button onclick="goNav(\'/hot?src=em&fresh=1\')" '
          'style="font-size:13.5px;padding:6px 14px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;background:#fff;'
          'cursor:pointer;color:#33506e">↻ 刷新数据</button>'
          '<input id="hotq" placeholder="搜代码/名称" '
          'oninput="hotFilter(this.value)" '
          'style="font-size:13.5px;padding:6px 12px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;outline:none">'
          "</div>"
        + (f'<div style="padding:8px 22px;color:#c0392b">'
           f"{_esc(err)}</div>" if err else "")
        + '<div style="padding:10px 22px 20px;overflow-x:auto">'
          '<table style="width:100%;border-collapse:collapse;'
          'font-size:15px">'
          '<thead><tr style="background:#eef3f9;color:#33506e">'
          '<th style="padding:8px">排名</th>'
          '<th style="padding:8px;text-align:left">代码</th>'
          '<th style="padding:8px;text-align:left">名称</th>'
          '<th style="padding:8px;text-align:right">最新价</th>'
          '<th style="padding:8px;text-align:right">涨跌额</th>'
          '<th style="padding:8px;text-align:right">涨跌幅</th>'
          '<th style="padding:8px">名次变动</th></tr></thead>'
        + f"<tbody>{body_rows}</tbody></table>"
          '<div style="color:#8494a7;font-size:12.5px;padding-top:8px">'
          "名次变动为东财人气榜口径（▲ 上升 / ▼ 下降）；"
          "点名称跳东财经典版。</div></div>"
        + "<script>function hotFilter(v){v=v.trim().toLowerCase();"
          "document.querySelectorAll('tbody tr').forEach(function(tr){"
          "var s=tr.getAttribute('data-s')||'';"
          "tr.style.display=(!v||s.toLowerCase().indexOf(v)>=0)"
          "?'':'none';});}</script>")
    return _page("🔥 股票热榜", "", "东财 / 雪球 / 同花顺", inner)


def _render_hot_ths(fresh=False):
    cache = _HOT_CACHE.setdefault("ths", {"ts": 0, "rows": None})
    try:
        if fresh or cache["rows"] is None \
                or time.time() - cache["ts"] >= 60:
            cache.update(ts=time.time(), rows=_ths_hot())
        rows, err = cache["rows"], ""
    except Exception as ex:
        rows, err = [], f"同花顺热榜取数失败：{ex}"
    now_s = time.strftime("%H:%M:%S", time.localtime())
    trs = []
    for r in rows:
        chg = r.get("chg")
        if isinstance(chg, (int, float)):
            cc = "#c0392b" if chg > 0 else "#1e8449" if chg < 0 else "#666"
            chg_s = (f'<span style="color:{cc};font-weight:700">'
                     f"{chg:+.2f}%</span>")
        else:
            chg_s = "—"
        price_s = (f"{r['price']:.2f}"
                   if isinstance(r.get("price"), (int, float)) else "—")
        medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(r["rk"], "")
        ana = (f'<div style="color:#8494a7;font-size:12.5px;'
               f'line-height:1.5">{_esc(r["analyse"])}…</div>'
               if r.get("analyse") else "")
        trs.append(
            f'<tr data-s="{r["code"]}{_esc(r.get("name") or "")}">'
            f'<td style="padding:7px 8px;text-align:center;'
            f'font-weight:700">{medal}{r["rk"]}</td>'
            f'<td style="padding:7px 8px">{r["code"]}</td>'
            f'<td style="padding:7px 8px"><a class="stk" '
            f'href="/jump?code={r["code"]}" '
            f'style="color:#1f3a5f;font-weight:600;text-decoration:none">'
            f'{_esc(r.get("name") or "—")}</a>{ana}</td>'
            f'<td style="padding:7px 8px;text-align:right">{price_s}</td>'
            f'<td style="padding:7px 8px;text-align:right">{chg_s}</td>'
            f'<td style="padding:7px 8px;text-align:right;'
            f'font-weight:700;color:#b3540e">{_fmt_wan(r.get("hot"))}</td>'
            "</tr>")
    body_rows = "".join(trs) or (
        '<tr><td colspan="6" style="text-align:center;color:#888;'
        'padding:18px">暂无数据</td></tr>')
    inner = (
        _hot_tabs("ths")
        + '<div style="padding:14px 22px 4px;display:flex;gap:10px;'
          'align-items:center;flex-wrap:wrap">'
          '<span style="color:#5a6b7f;font-size:13.5px">数据来源：'
          '同花顺热榜（小时榜，官方深度 100 名）· 更新 '
        + now_s + '</span>'
          '<button onclick="goNav(\'/hot?src=ths&fresh=1\')" '
          'style="font-size:13.5px;padding:6px 14px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;background:#fff;'
          'cursor:pointer;color:#33506e">↻ 刷新数据</button>'
          '<input id="hotq" placeholder="搜代码/名称" '
          'oninput="hotFilter(this.value)" '
          'style="font-size:13.5px;padding:6px 12px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;outline:none">'
          "</div>"
        + (f'<div style="padding:8px 22px;color:#c0392b">'
           f"{_esc(err)}</div>" if err else "")
        + '<div style="padding:10px 22px 20px;overflow-x:auto">'
          '<table style="width:100%;border-collapse:collapse;'
          'font-size:15px">'
          '<thead><tr style="background:#eef3f9;color:#33506e">'
          '<th style="padding:8px">排名</th>'
          '<th style="padding:8px;text-align:left">代码</th>'
          '<th style="padding:8px;text-align:left">名称 / 上榜分析</th>'
          '<th style="padding:8px;text-align:right">最新价</th>'
          '<th style="padding:8px;text-align:right">涨跌幅</th>'
          '<th style="padding:8px;text-align:right">热度</th>'
          "</tr></thead>"
        + f"<tbody>{body_rows}</tbody></table>"
          '<div style="color:#8494a7;font-size:12.5px;padding-top:8px">'
          "热度与上榜分析为同花顺口径；点名称跳东财经典版。</div></div>"
        + "<script>function hotFilter(v){v=v.trim().toLowerCase();"
          "document.querySelectorAll('tbody tr').forEach(function(tr){"
          "var s=tr.getAttribute('data-s')||'';"
          "tr.style.display=(!v||s.toLowerCase().indexOf(v)>=0)"
          "?'':'none';});}</script>")
    return _page("🔥 股票热榜", "", "东财 / 雪球 / 同花顺", inner)



TOK_STATE_PATH = os.path.join(APP_DIR, "tok_state.json")


def _tok_state():
    return load_json(TOK_STATE_PATH, {})


def _tok_mark(key, ok, msg="", auth=False):
    """记录各平台接口的最近成败；auth 类失败每天弹一次通知提醒。"""
    try:
        st = _tok_state()
        now = datetime.now(LOCAL_TZ)
        e = st.get(key) or {}
        if ok:
            e["ok"] = f"{now:%Y-%m-%d %H:%M}"
            e.pop("err", None)
        else:
            e["err"] = (f"{now:%Y-%m-%d %H:%M} " + (msg or ""))[:120]
            if auth and e.get("alerted") != f"{now:%Y-%m-%d}":
                e["alerted"] = f"{now:%Y-%m-%d}"
                st[key] = e
                save_json(TOK_STATE_PATH, st)
                notify("⚠️ 令牌可能失效",
                       f"{key} 接口拒绝了当前令牌，请到设置页更新",
                       url="/settings")
                return
        st[key] = e
        save_json(TOK_STATE_PATH, st)
    except Exception:
        pass


def _tok_status_line(key, name):
    e = _tok_state().get(key) or {}
    if e.get("err"):
        return f"{name}：最近失败 {e['err']}"
    if e.get("ok"):
        return f"{name}：最近成功 {e['ok']}"
    return f"{name}：还没抓过"


def _parse_cookie_blob(raw, main_key):
    """设置里粘的可以是单个令牌值，也可以是整串 Cookie。"""
    raw = (raw or "").strip()
    if not raw:
        return {}
    if "=" in raw:
        out = {}
        for part in raw.split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                out[k.strip()] = v.strip()
        if out:
            if "%" in out.get(main_key, ""):
                out[main_key] = urllib.parse.unquote(out[main_key])
            return out
    if "%" in raw:
        raw = urllib.parse.unquote(raw)
    return {main_key: raw}


def _cookie_hdr(raw, main_key):
    d = _parse_cookie_blob(raw, main_key)
    return "; ".join(f"{k}={v}" for k, v in d.items())


def _xq_cookies():
    """雪球 Cookie：匿名握手拿 acw_tc，再叠加用户粘的令牌/整串 Cookie。"""
    import http.cookiejar
    cj = http.cookiejar.CookieJar()
    ua = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
          "AppleWebKit/537.36"}
    home = urllib.request.Request("https://xueqiu.com/", headers=ua)
    for direct in (True, False):
        try:
            hs = [urllib.request.HTTPCookieProcessor(cj)]
            if direct:
                hs.insert(0, urllib.request.ProxyHandler({}))
            urllib.request.build_opener(*hs).open(home, timeout=20).read()
            break
        except Exception:
            continue
    cookies = {c.name: c.value for c in cj}
    cookies.update(_parse_cookie_blob(
        _load_settings().get("xq_token"), "xq_a_token"))
    hdr = "; ".join(f"{k}={v}" for k, v in cookies.items())
    return hdr, cookies


def _xq_hot():
    """雪球关注榜：握手＋令牌/Cookie，按 7 日新增关注排序，最多 500。"""
    ua = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
          "AppleWebKit/537.36"}
    cookie_hdr, cookies = _xq_cookies()
    has_tok = "xq_a_token" in cookies
    api = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    rows = []
    for page in range(1, 6):
        url = ("https://stock.xueqiu.com/v5/stock/screener/quote/"
               f"list.json?page={page}&size=100&order=desc"
               "&order_by=follow7d&market=CN&type=sh_sz")
        req = urllib.request.Request(
            url, headers=dict(ua, Referer="https://xueqiu.com/",
                              Cookie=cookie_hdr))
        try:
            resp = api.open(req, timeout=25)
        except Exception:
            resp = urllib.request.urlopen(req, timeout=25)
        with resp as r:
            body = r.read().decode("utf-8", "replace")
        try:
            d = json.loads(body)
        except Exception:
            _tok_mark("xq", False, "接口返回非数据（被拦截）",
                      auth=has_tok)
            raise RuntimeError("雪球接口返回的不是数据（被拦截，"
                               "多半是 Cookie 不全，请粘整串 Cookie）")
        if d.get("error_code") not in (0, None):
            msg = (f"error_code={d.get('error_code')} "
                   f"{d.get('error_description') or ''}").strip()
            _tok_mark("xq", False, msg, auth=has_tok)
            raise RuntimeError(f"雪球接口拒绝：{msg}")
        items = (d.get("data") or {}).get("list") or []
        for it in items:
            sym = it.get("symbol") or ""
            rows.append({"rk": len(rows) + 1, "code": sym[2:],
                         "mkt": sym[:2], "name": it.get("name") or "",
                         "price": it.get("current"),
                         "chg": it.get("percent"),
                         "f7": it.get("follow7d"),
                         "fall": it.get("follow")})
        if len(items) < 100:
            break
    if not rows:
        tail = (cookies.get("xq_a_token") or "")[-4:]
        _tok_mark("xq", False, "接口返回空列表", auth=has_tok)
        raise RuntimeError(
            "雪球接口返回空列表" +
            (f"（已存令牌尾号 …{tail}，请核对是否粘对；"
             "或改粘整串 Cookie）" if has_tok else "（未存令牌）"))
    _tok_mark("xq", True)
    return rows



ART_PATH = os.path.join(APP_DIR, "art_hot.json")
_ART_TABS = [("xq", "雪球热门"), ("tgb", "淘股吧"), ("jy", "韭研公社")]
_ART_NAMES = {"xq": "雪球", "tgb": "淘股吧", "jy": "韭研公社"}


def _art_load():
    d = load_json(ART_PATH, {})
    return d if isinstance(d, dict) else {}


def _art_plain(raw, n):
    import html as _h
    t = re.sub(r"<[^>]+>", " ", raw or "")
    t = _h.unescape(t)
    t = re.sub(r"\s+", " ", t).strip()
    return t[:n] + ("…" if len(t) > n else "")


def _xq_timeline_items(d):
    """把雪球时间线接口的返回解析成文章条目（前 20）。"""
    items = []
    items = []
    for s in (d.get("list") or []):
        try:
            it = json.loads(s) if isinstance(s, str) else s
        except Exception:
            continue
        if not isinstance(it, dict):
            continue
        user = it.get("user") or {}
        text = _art_plain(it.get("text") or "", 150)
        title = _art_plain(it.get("title") or "", 60) or text[:32]
        if not title:
            continue
        ts = it.get("created_at") or 0
        tm = ""
        if ts:
            tm = datetime.fromtimestamp(
                ts / 1000, LOCAL_TZ).strftime("%m-%d %H:%M")
        tgt = it.get("target") or f"/{user.get('id')}/{it.get('id')}"
        items.append({
            "title": title, "author": user.get("screen_name") or "",
            "time": tm, "excerpt": text,
            "url": "https://xueqiu.com" + tgt,
            "meta": (f"💬 {it.get('reply_count') or 0} · "
                     f"👍 {it.get('like_count') or 0} · "
                     f"转 {it.get('retweet_count') or 0}")})
        if len(items) >= 20:
            break
    return items


def _art_fetch_xq():
    ua = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
          "AppleWebKit/537.36"}
    cookie_hdr, cookies = _xq_cookies()
    url = ("https://xueqiu.com/v4/statuses/public_timeline_by_category"
           ".json?since_id=-1&max_id=-1&count=30&category=-1")
    req = urllib.request.Request(
        url, headers=dict(ua, Referer="https://xueqiu.com/",
                          Cookie=cookie_hdr))
    try:
        with _open_direct(req, timeout=25) as r:
            body = r.read().decode("utf-8", "replace")
    except Exception:
        with urllib.request.urlopen(req, timeout=25) as r:
            body = r.read().decode("utf-8", "replace")
    d = json.loads(body)
    if isinstance(d, dict) and d.get("error_code") not in (0, None):
        raise RuntimeError(
            f"雪球热门被拒：error_code={d.get('error_code')}")
    items = _xq_timeline_items(d)
    if not items:
        raise RuntimeError("雪球热门返回空（Cookie 可能不全或已失效）")
    return items


def _art_parse_jy(body):
    dom = _Dom()
    dom.feed(body)
    items = []
    seen = set()
    for node in _walk(dom.root):
        if "book-title" not in (node.attrs.get("class") or ""):
            continue
        title = _text_of(node).strip()
        if not title or title in seen:
            continue
        card = node
        for _ in range(6):
            if card.parent is None or card.tag in ("li", "section"):
                break
            card = card.parent
        if any("topBtn" in (d.attrs.get("class") or "")
               for d in _walk(card)):
            continue  # 置顶官方帖不算热度
        seen.add(title)

        def first(clsname, _card=card):
            for d in _walk(_card):
                if clsname in (d.attrs.get("class") or ""):
                    return _text_of(d).strip()
            return ""

        url = ""
        for d in _walk(card):
            href = d.attrs.get("href") or ""
            if d.tag == "a" and href.startswith("/a/"):
                url = "https://www.jiuyangongshe.com" + href
                break
        items.append({
            "title": title, "author": first("fs16-bold"),
            "time": first("fs13-ash")[:16],
            "excerpt": _art_plain(first("text-box"), 150),
            "url": url or "https://www.jiuyangongshe.com/square_hot",
            "meta": ""})
        if len(items) >= 20:
            break
    if not items:
        raise RuntimeError("韭研公社热度页没解析到文章（页面结构可能变了）")
    return items


def _art_fetch_jy():
    ua = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
          "AppleWebKit/537.36 Chrome/120 Safari/537.36"}
    hdr = _cookie_hdr(_load_settings().get("jy_token"), "token")
    req = urllib.request.Request(
        "https://www.jiuyangongshe.com/square_hot",
        headers=dict(ua, **({"Cookie": hdr} if hdr else {})))
    try:
        with _open_direct(req, timeout=25) as r:
            body = r.read().decode("utf-8", "replace")
    except Exception:
        with urllib.request.urlopen(req, timeout=25) as r:
            body = r.read().decode("utf-8", "replace")
    return _art_parse_jy(body)


def _art_fetch_tgb():
    raise RuntimeError("淘股吧综合推荐接入中（下一版上线）")


_ART_FETCHERS = {"xq": _art_fetch_xq, "tgb": _art_fetch_tgb,
                 "jy": _art_fetch_jy}


def _chrome_cookie_str(host_like):
    """v104ar（2026-12-16 用户定自动获取）：从本机 Chrome Cookie
    库读某域名全部 Cookie 拼成请求头（同东财解密法）。"""
    try:
        import hashlib as _hl
        db = os.path.expanduser(
            "~/Library/Application Support/Google/Chrome/Default/Cookies")
        if not os.path.isfile(db):
            return ""
        key_b64 = subprocess.run(
            ["security", "find-generic-password", "-w",
             "-s", "Chrome Safe Storage"],
            capture_output=True, text=True, timeout=60).stdout.strip()
        if not key_b64:
            return ""
        key = _hl.pbkdf2_hmac("sha1", key_b64.encode(),
                              b"saltysalt", 1003, dklen=16)
        tmp = tempfile.mktemp(suffix=".db")
        shutil.copy(db, tmp)
        try:
            con = sqlite3.connect(tmp)
            rows = con.execute(
                "SELECT name, encrypted_value FROM cookies "
                "WHERE host_key LIKE ?", ("%" + host_like,)).fetchall()
            con.close()
        finally:
            os.unlink(tmp)
        pairs = []
        for name, enc in rows:
            if not enc or enc[:3] != b"v10":
                continue
            p = subprocess.run(
                ["openssl", "enc", "-d", "-aes-128-cbc",
                 "-K", key.hex(), "-iv", (b" " * 16).hex()],
                input=enc[3:], capture_output=True, timeout=10)
            val = p.stdout
            if len(val) > 32:
                try:
                    val[32:].decode()
                    val = val[32:]
                except UnicodeDecodeError:
                    pass
            v = val.decode("utf-8", "replace").strip()
            if v:
                pairs.append(f"{name}={v}")
        return "; ".join(pairs)
    except Exception:
        return ""


def _art_cookies_auto():
    """抓取前自动从 Chrome 刷新三家 Cookie 并保存。"""
    try:
        s = _load_settings()
        changed = False
        for key, host in (("xq_token", "xueqiu.com"),
                          ("tgb_token", "taoguba.com.cn"),
                          ("jy_token", "jiuyangongshe.com")):
            auto = _chrome_cookie_str(host)
            if auto and auto != (s.get(key) or ""):
                s[key] = auto
                changed = True
        if changed:
            _save_settings(s)
    except Exception:
        pass


def _art_fetch_all(manual=False):
    _art_cookies_auto()
    s = _load_settings()
    if not s.get("art_enabled", True) and not manual:
        return
    store = _art_load()
    now = datetime.now(LOCAL_TZ)
    for key, fn in _ART_FETCHERS.items():
        try:
            items = fn()
            store[key] = {"ts": f"{now:%Y-%m-%d %H:%M}",
                          "items": items, "err": ""}
            if key != "tgb":
                _tok_mark(key, True)
        except Exception as e:
            old = store.get(key) or {}
            old["err"] = str(e)[:110]
            store[key] = old
            if key != "tgb":
                auth = key == "xq" or bool(
                    (s.get(f"{key}_token") or "").strip())
                _tok_mark(key, False, str(e)[:80], auth=auth)
    store["_last"] = time.time()
    save_json(ART_PATH, store)


def art_loop():
    while True:
        try:
            s = _load_settings()
            if s.get("art_enabled", True):
                store = _art_load()
                gap = float(s.get("art_interval_min", 30)) * 60
                if time.time() - float(store.get("_last") or 0) >= gap:
                    _art_fetch_all()
        except Exception:
            pass
        time.sleep(20)


def _art_tabs(active):
    btns = ""
    for key, lab in _ART_TABS:
        on = key == active
        btns += (
            f'<button onclick="goNav(\'/art?src={key}\')" '
            'style="font-size:14.5px;padding:7px 18px;border-radius:18px;'
            'border:1px solid #b9c8dc;cursor:pointer;'
            + ('background:#1f3a5f;color:#fff;font-weight:700'
               if on else 'background:#fff;color:#33507e')
            + f'">{lab}</button>')
    return ('<div style="display:flex;gap:8px;flex-wrap:wrap;'
            f'margin:2px 0 12px">{btns}</div>')



ANNOT_PATH = os.path.join(APP_DIR, "annotations.json")
ANNOT_IMG_DIR = os.path.join(APP_DIR, "annot_img")
_ANNOT_LOCK = threading.Lock()
_ANNOT_CSS = "#annotbtn{position:fixed;right:18px;bottom:100px;z-index:99990;width:54px;height:54px;border-radius:50%;border:none;background:#1f3a5f;color:#fff;font-size:23px;cursor:pointer;box-shadow:0 4px 16px rgba(10,25,47,.45)}\n#annotbtn:hover{background:#2a4d7d}\n#annotcnt{position:absolute;top:-5px;right:-5px;background:#d64545;color:#fff;font-size:11px;min-width:19px;height:19px;border-radius:10px;line-height:19px;padding:0 5px;font-style:normal}\n#annotpanel{position:fixed;top:0;right:0;width:352px;max-width:94vw;height:100%;background:#fdfdfe;z-index:99991;box-shadow:-6px 0 24px rgba(10,25,47,.28);display:none;flex-direction:column;font-family:'PingFang SC','Microsoft YaHei',sans-serif;color:#1c2733}\n#annotpanel.open{display:flex}\n.ap-head{display:flex;align-items:center;justify-content:space-between;background:#1f3a5f;color:#fff;padding:11px 14px;font-size:15px;font-weight:700}\n.ap-x{cursor:pointer;font-size:16px;padding:2px 6px}\n.ap-hls{border-bottom:1px solid #e3eaf3;max-height:22%;overflow:auto}\n.ap-hlrow{display:flex;gap:8px;align-items:flex-start;padding:7px 12px;font-size:13px;border-bottom:1px dashed #e8eef5}\n.ap-hlrow .q{flex:1;color:#6b5d10;background:#fff6cf;border-radius:4px;padding:2px 6px;cursor:pointer;line-height:1.5}\n.ap-del{cursor:pointer;color:#b3402e;flex:none;padding:2px 4px}\n.ap-list{flex:1;overflow:auto;padding:10px 12px}\n.ap-cm{border:1px solid #e0e8f2;border-radius:10px;padding:9px 11px;margin:0 0 10px;background:#fff}\n.ap-cm.flash{border-color:#f59e0b;background:#fff8e6}\n.ap-cmeta{display:flex;justify-content:space-between;color:#8a99ab;font-size:12px;margin:0 0 5px}\n.ap-cq{display:block;background:#fff6cf;color:#6b5d10;border-radius:5px;padding:3px 7px;font-size:12.5px;margin:0 0 6px;cursor:pointer;line-height:1.5}\n.ap-ctext{font-size:14px;line-height:1.65;white-space:pre-wrap;word-break:break-word}\n.ap-cimgs{margin:7px 0 0}\n.ap-cimgs img{width:74px;height:74px;object-fit:cover;border-radius:7px;margin:0 6px 6px 0;cursor:pointer;border:1px solid #dbe4f0}\n.ap-empty{color:#8a99ab;font-size:13.5px;text-align:center;padding:22px 0;line-height:1.8}\n.ap-pend{border-top:1px solid #e3eaf3;padding:8px 12px 0;display:none}\n.ap-pend .q{background:#fff6cf;color:#6b5d10;border-radius:5px;padding:3px 7px;font-size:12.5px;line-height:1.5}\n.ap-pend .x{color:#b3402e;cursor:pointer;margin-left:6px}\n.ap-pimgs{padding:6px 0 0}\n.ap-pimgs span{position:relative;display:inline-block;margin:0 6px 6px 0}\n.ap-pimgs img{width:52px;height:52px;object-fit:cover;border-radius:6px;border:1px solid #dbe4f0}\n.ap-pimgs b{position:absolute;top:-6px;right:-6px;background:#d64545;color:#fff;width:17px;height:17px;border-radius:50%;font-size:11px;line-height:17px;text-align:center;cursor:pointer}\n.ap-comp{border-top:1px solid #e3eaf3;padding:10px 12px 12px}\n.ap-comp textarea{width:100%;box-sizing:border-box;height:74px;border:1px solid #c9d6e6;border-radius:9px;padding:8px 10px;font-size:14px;line-height:1.55;resize:vertical;font-family:inherit}\n.ap-row{display:flex;gap:8px;margin:8px 0 0}\n.ap-imgbtn{border:1px solid #b9c8dc;background:#fff;color:#33507e;border-radius:16px;padding:5px 14px;font-size:13px;cursor:pointer}\n.ap-send{margin-left:auto;border:none;background:#1f3a5f;color:#fff;border-radius:16px;padding:6px 22px;font-size:14px;font-weight:700;cursor:pointer}\n#annotbar{position:fixed;z-index:99992;background:#1f3a5f;border-radius:9px;padding:4px;display:none;box-shadow:0 6px 18px rgba(10,25,47,.4)}\n#annotbar button{border:none;background:transparent;color:#fff;font-size:13.5px;padding:5px 10px;cursor:pointer;border-radius:6px}\n#annotbar button:hover{background:#2a4d7d}\nmark.annot-hl{background:#ffe58a;color:inherit;padding:0 1px;border-radius:2px;cursor:pointer}\nmark.annot-hl.flash{background:#ffb340}\n.nannot{float:right;border:1px solid #b9c8dc;background:#fff;color:#33507e;border-radius:13px;padding:2px 11px;font-size:12.5px;cursor:pointer;margin:2px 0 0 8px}\n.nannot:hover{background:#eaf1fa}\n#topbtn{position:fixed;right:22px;bottom:166px;z-index:99989;width:46px;height:46px;border-radius:50%;border:none;padding:0;background:rgba(31,58,95,.85);color:#fff;font-size:21px;line-height:46px;text-align:center;cursor:pointer;box-shadow:0 4px 14px rgba(10,25,47,.4);opacity:0;pointer-events:none;transition:opacity .25s ease}\n#topbtn:hover{background:rgba(42,77,125,.95)}\n#topbtn.on{opacity:1;pointer-events:auto}\n"
_ANNOT_JS = "(function(){\nvar KEY = window.ANNOT_KEY || '';\nvar DOCMODE = !!window.ANNOT_DOC;\nvar DATA = window.ANNOT_DATA || {hl:[], cm:[]};\nif (!DATA.hl) DATA.hl = [];\nif (!DATA.cm) DATA.cm = [];\nvar TITLE = '';\nvar pendHl = null, pendImgs = [], seq = 0, listShown = false;\nfunction $(id){ return document.getElementById(id); }\nfunction esc(s){ return String(s == null ? '' : s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/\"/g,'&quot;'); }\nfunction nid(){ seq++; return 'a' + Date.now().toString(36) + seq; }\nfunction p2(n){ return (n < 10 ? '0' : '') + n; }\nfunction fmtT(ts){ var d = new Date(ts); return (d.getMonth()+1) + '-' + d.getDate() + ' ' + p2(d.getHours()) + ':' + p2(d.getMinutes()); }\nfunction rootEl(){ return document.querySelector('.reportcard') || document.body; }\nfunction save(){\n  if (!KEY) return;\n  fetch('/annot/save', {method:'POST', headers:{'Content-Type':'application/json'},\n    body: JSON.stringify({key: KEY, hl: DATA.hl, cm: DATA.cm})}).then(function(){ updBadge(); });\n}\nfunction updBadge(){ var c = $('annotcnt'); if (c) c.textContent = DATA.cm.length ? String(DATA.cm.length) : ''; }\nvar btn = document.createElement('button');\nbtn.id = 'annotbtn'; btn.title = '评论 / 划重点';\nbtn.innerHTML = '💬<i id=\"annotcnt\"></i>';\nbtn.addEventListener('click', function(){ togglePanel(); });\nif (DOCMODE) document.body.appendChild(btn);\nvar tbtn = document.createElement('button');\ntbtn.id = 'topbtn'; tbtn.title = '回顶部'; tbtn.innerHTML = '↑';\ntbtn.addEventListener('click', function(){\n  if ('scrollBehavior' in document.documentElement.style) {\n    try { window.scrollTo({top: 0, left: 0, behavior: 'smooth'}); return; } catch(e){}\n  }\n  window.scrollTo(0, 0);\n});\nif (DOCMODE) {\n  document.body.appendChild(tbtn);\n  var updTop = function(){\n    var y = window.scrollY || document.documentElement.scrollTop || 0;\n    tbtn.className = y > 500 ? 'on' : '';\n  };\n  window.addEventListener('scroll', updTop);\n  updTop();\n}\nvar panel = document.createElement('div');\npanel.id = 'annotpanel';\npanel.innerHTML =\n  '<div class=\"ap-head\"><span id=\"aptitle\">💬 评论</span><span class=\"ap-x\" id=\"apclose\">✕</span></div>' +\n  '<div class=\"ap-hls\" id=\"aphls\"></div>' +\n  '<div class=\"ap-list\" id=\"aplist\"></div>' +\n  '<div class=\"ap-pend\" id=\"append\"></div>' +\n  '<div class=\"ap-comp\"><textarea id=\"aptext\" placeholder=\"写评论…（编辑框里可直接粘贴图片）\"></textarea>' +\n  '<div class=\"ap-row\"><button class=\"ap-imgbtn\" id=\"apimgbtn\">📷 加图</button>' +\n  '<input type=\"file\" id=\"apfile\" accept=\"image/*\" multiple style=\"display:none\">' +\n  '<button class=\"ap-send\" id=\"apsend\">发送</button></div></div>';\ndocument.body.appendChild(panel);\nfunction openPanel(){ panel.className = 'open'; if (!listShown){ renderAll(); } }\nfunction closePanel(){ panel.className = ''; }\nfunction togglePanel(){ if (panel.className === 'open') closePanel(); else openPanel(); }\n$('apclose').addEventListener('click', closePanel);\nfunction hlById(id){ for (var i = 0; i < DATA.hl.length; i++) if (DATA.hl[i].id === id) return DATA.hl[i]; return null; }\nfunction renderHls(){\n  var box = $('aphls');\n  if (!DOCMODE || !DATA.hl.length){ box.innerHTML = ''; return; }\n  var h = '<div style=\"padding:8px 12px 2px;color:#8a99ab;font-size:12.5px\">🖍 划重点 ' + DATA.hl.length + ' 条（点条目跳到原文）</div>';\n  for (var i = 0; i < DATA.hl.length; i++){\n    var x = DATA.hl[i];\n    h += '<div class=\"ap-hlrow\"><span class=\"q\" data-jump=\"' + x.id + '\">' + esc(x.q.length > 90 ? x.q.substring(0, 90) + '…' : x.q) + '</span><span class=\"ap-del\" data-delhl=\"' + x.id + '\" title=\"删除这条划重点\">✕</span></div>';\n  }\n  box.innerHTML = h;\n}\nfunction renderList(){\n  listShown = true;\n  var box = $('aplist');\n  if (!DATA.cm.length){ box.innerHTML = '<div class=\"ap-empty\">还没有评论。<br>' + (DOCMODE ? '选中正文里的文字可以「划重点」，<br>也可以直接在下面写评论。' : '在下面写第一条评论吧。') + '</div>'; return; }\n  var h = '';\n  for (var i = DATA.cm.length - 1; i >= 0; i--){\n    var c = DATA.cm[i];\n    h += '<div class=\"ap-cm\" id=\"cm-' + c.id + '\"><div class=\"ap-cmeta\"><span>' + fmtT(c.ts) + '</span><span class=\"ap-del\" data-delcm=\"' + c.id + '\">删除</span></div>';\n    if (c.hl){ var x = hlById(c.hl); if (x) h += '<span class=\"ap-cq\" data-jump=\"' + x.id + '\">「' + esc(x.q.length > 80 ? x.q.substring(0, 80) + '…' : x.q) + '」</span>'; }\n    if (c.text) h += '<div class=\"ap-ctext\">' + esc(c.text) + '</div>';\n    if (c.imgs && c.imgs.length){ h += '<div class=\"ap-cimgs\">'; for (var j = 0; j < c.imgs.length; j++) h += '<img src=\"/annot-img/' + esc(c.imgs[j]) + '\" onclick=\"window.open(this.src)\">'; h += '</div>'; }\n    h += '</div>';\n  }\n  box.innerHTML = h;\n}\nfunction renderPend(){\n  var box = $('append');\n  var h = '';\n  if (pendHl){ var x = hlById(pendHl); if (x) h += '<div>评论这段：<span class=\"q\">「' + esc(x.q.length > 70 ? x.q.substring(0, 70) + '…' : x.q) + '」</span><span class=\"x\" id=\"apqx\">✕</span></div>'; }\n  if (pendImgs.length){ h += '<div class=\"ap-pimgs\">'; for (var i = 0; i < pendImgs.length; i++) h += '<span><img src=\"/annot-img/' + esc(pendImgs[i]) + '\"><b data-delimg=\"' + i + '\">✕</b></span>'; h += '</div>'; }\n  box.innerHTML = h;\n  box.style.display = h ? 'block' : 'none';\n  var qx = $('apqx'); if (qx) qx.addEventListener('click', function(){ pendHl = null; renderPend(); });\n  var bs = box.querySelectorAll('[data-delimg]');\n  for (var k = 0; k < bs.length; k++) bs[k].addEventListener('click', function(){ pendImgs.splice(parseInt(this.getAttribute('data-delimg'), 10), 1); renderPend(); });\n}\nfunction renderAll(){ renderHls(); renderList(); renderPend(); updBadge(); var t = $('aptitle'); if (t) t.textContent = '💬 评论' + (TITLE ? ' · ' + (TITLE.length > 22 ? TITLE.substring(0, 22) + '…' : TITLE) : ''); }\npanel.addEventListener('click', function(ev){\n  var el = ev.target;\n  if (el.getAttribute('data-delcm')){\n    if (!confirm('删除这条评论？')) return;\n    var id = el.getAttribute('data-delcm');\n    DATA.cm = DATA.cm.filter(function(c){ return c.id !== id; });\n    save(); renderList(); return;\n  }\n  if (el.getAttribute('data-delhl')){\n    delHl(el.getAttribute('data-delhl')); return;\n  }\n  if (el.getAttribute('data-jump')){ jumpToMark(el.getAttribute('data-jump')); }\n});\nfunction unwrapMark(m){\n  var p = m.parentNode; if (!p) return;\n  p.replaceChild(document.createTextNode(m.textContent), m);\n  if (p.normalize) p.normalize();\n}\nfunction delHl(id){\n  var m = document.querySelector('mark[data-hid=\"' + id + '\"]');\n  if (m) unwrapMark(m);\n  DATA.hl = DATA.hl.filter(function(x){ return x.id !== id; });\n  for (var i = 0; i < DATA.cm.length; i++) if (DATA.cm[i].hl === id) DATA.cm[i].hl = null;\n  if (pendHl === id) pendHl = null;\n  save(); renderAll();\n}\nfunction jumpToMark(id){\n  var m = document.querySelector('mark[data-hid=\"' + id + '\"]');\n  if (!m) return;\n  m.scrollIntoView({block: 'center'});\n  m.className = 'annot-hl flash';\n  setTimeout(function(){ m.className = 'annot-hl'; }, 1300);\n}\nfunction flashCm(hlId){\n  openPanel();\n  for (var i = 0; i < DATA.cm.length; i++){\n    if (DATA.cm[i].hl === hlId){\n      var el = $('cm-' + DATA.cm[i].id);\n      if (el){ el.scrollIntoView({block: 'center'}); el.className = 'ap-cm flash'; setTimeout(function(){ el.className = 'ap-cm'; }, 1300); }\n      return;\n    }\n  }\n}\n$('apsend').addEventListener('click', function(){\n  var t = $('aptext').value.replace(/^\\s+|\\s+$/g, '');\n  if (!t && !pendImgs.length) return;\n  DATA.cm.push({id: nid(), ts: Date.now(), text: t, imgs: pendImgs.slice(0), hl: pendHl || null});\n  pendImgs = []; pendHl = null; $('aptext').value = '';\n  save(); renderAll();\n  $('aplist').scrollTop = 0;\n});\nfunction upFile(f){\n  if (!f || f.type.indexOf('image/') !== 0) return;\n  var rd = new FileReader();\n  rd.onload = function(){\n    var du = String(rd.result);\n    var ext = (f.type.split('/')[1] || 'png').replace('jpeg', 'jpg');\n    fetch('/annot/upload', {method:'POST', headers:{'Content-Type':'application/json'},\n      body: JSON.stringify({data: du.split(',')[1] || '', ext: ext})}).then(function(r){ return r.json(); }).then(function(j){\n      if (j && j.name){ pendImgs.push(j.name); renderPend(); } else alert('图片上传失败');\n    });\n  };\n  rd.readAsDataURL(f);\n}\n$('apimgbtn').addEventListener('click', function(){ $('apfile').click(); });\n$('apfile').addEventListener('change', function(){ for (var i = 0; i < this.files.length; i++) upFile(this.files[i]); this.value = ''; });\n$('aptext').addEventListener('paste', function(ev){\n  var items = (ev.clipboardData || {}).items || [];\n  for (var i = 0; i < items.length; i++) if (items[i].type && items[i].type.indexOf('image/') === 0){ upFile(items[i].getAsFile()); ev.preventDefault(); }\n});\nfunction wrapRange(range, id){\n  var m = document.createElement('mark');\n  m.className = 'annot-hl'; m.setAttribute('data-hid', id);\n  try { range.surroundContents(m); return m; } catch(e){}\n  try { m.appendChild(range.extractContents()); range.insertNode(m); return m; } catch(e2){ return null; }\n}\nfunction countOccBefore(q, range){\n  try {\n    var pre = document.createRange();\n    pre.setStart(rootEl(), 0);\n    pre.setEnd(range.startContainer, range.startOffset);\n    var txt = pre.toString(), n = 0, i = 0;\n    while (true){ i = txt.indexOf(q, i); if (i < 0) break; n++; i += Math.max(1, q.length); }\n    return n;\n  } catch(e){ return 0; }\n}\nfunction findAndWrap(h){\n  var root = rootEl(), sc = window.scrollY, tries = 0;\n  try {\n    window.getSelection().removeAllRanges();\n    var need = (h.occ || 0) + 1;\n    while (tries < need + 8){\n      if (!window.find(h.q)) break;\n      tries++;\n      if (tries < need) continue;\n      var sel = window.getSelection();\n      if (!sel.rangeCount) break;\n      var m = wrapRange(sel.getRangeAt(0), h.id);\n      if (!m) break;\n      if (root.contains(m)){ sel.removeAllRanges(); window.scrollTo(0, sc); return true; }\n      unwrapMark(m); need++;\n    }\n  } catch(e){}\n  try { window.getSelection().removeAllRanges(); } catch(e){}\n  window.scrollTo(0, sc);\n  return false;\n}\nfunction bindMarks(){\n  var ms = document.querySelectorAll('mark.annot-hl');\n  for (var i = 0; i < ms.length; i++){\n    if (ms[i].getAttribute('data-bd')) continue;\n    ms[i].setAttribute('data-bd', '1');\n    ms[i].addEventListener('click', function(){ flashCm(this.getAttribute('data-hid')); });\n  }\n}\nfunction applyAll(){\n  if (!DOCMODE) return;\n  for (var i = 0; i < DATA.hl.length; i++){\n    if (!document.querySelector('mark[data-hid=\"' + DATA.hl[i].id + '\"]')) findAndWrap(DATA.hl[i]);\n  }\n  bindMarks();\n}\nvar bar = null;\nfunction hideBar(){ if (bar) bar.style.display = 'none'; }\nfunction showBar(range, q){\n  if (!bar){\n    bar = document.createElement('div');\n    bar.id = 'annotbar';\n    bar.innerHTML = '<button id=\"abhl\">🖍 划重点</button><button id=\"abcm\">💬 评论这段</button>';\n    document.body.appendChild(bar);\n    $('abhl').addEventListener('mousedown', function(ev){ ev.preventDefault(); doHl(false); });\n    $('abcm').addEventListener('mousedown', function(ev){ ev.preventDefault(); doHl(true); });\n  }\n  bar._range = range; bar._q = q;\n  var r = range.getBoundingClientRect();\n  bar.style.display = 'block';\n  bar.style.left = Math.max(4, Math.min(window.innerWidth - 190, r.left + r.width / 2 - 90)) + 'px';\n  bar.style.top = Math.max(4, r.top - 44) + 'px';\n}\nfunction doHl(withCm){\n  if (!bar || !bar._range) return;\n  var range = bar._range, q = bar._q;\n  var occ = countOccBefore(q, range);\n  var id = nid();\n  var m = wrapRange(range, id);\n  hideBar();\n  try { window.getSelection().removeAllRanges(); } catch(e){}\n  if (!m){ alert('这段跨度太大了，选短一点再试'); return; }\n  DATA.hl.push({id: id, q: q, occ: occ});\n  bindMarks(); save(); renderHls();\n  if (withCm){ pendHl = id; renderPend(); openPanel(); $('aptext').focus(); }\n}\nif (DOCMODE){\n  document.addEventListener('mouseup', function(ev){\n    if (panel.contains(ev.target) || (bar && bar.contains(ev.target))) return;\n    setTimeout(function(){\n      var sel = window.getSelection();\n      var t = sel ? String(sel.toString()).replace(/^\\s+|\\s+$/g, '') : '';\n      if (!t || !sel.rangeCount){ hideBar(); return; }\n      var range = sel.getRangeAt(0);\n      if (!rootEl().contains(range.startContainer)){ hideBar(); return; }\n      showBar(range, t);\n    }, 10);\n  });\n  document.addEventListener('click', function(ev){\n    var s = window.getSelection();\n    if (s && String(s).length > 0 && rootEl().contains(ev.target) && !panel.contains(ev.target) && !(ev.target.closest && ev.target.closest('a'))){\n      ev.stopPropagation(); ev.preventDefault();\n    }\n  }, true);\n}\ndocument.addEventListener('click', function(ev){\n  var el = ev.target;\n  while (el && el !== document.body){ if (el.getAttribute && el.getAttribute('data-akey')) break; el = el.parentNode; }\n  if (el && el.getAttribute && el.getAttribute('data-akey')) annotOpen(el.getAttribute('data-akey'), el.getAttribute('data-atitle') || '');\n});\nwindow.annotOpen = function(key, title){\n  KEY = key; TITLE = title || ''; listShown = false;\n  fetch('/annot/get?key=' + encodeURIComponent(key)).then(function(r){ return r.json(); }).then(function(j){\n    DATA = j || {hl:[], cm:[]};\n    if (!DATA.hl) DATA.hl = [];\n    if (!DATA.cm) DATA.cm = [];\n    pendHl = null; pendImgs = [];\n    renderAll(); openPanel();\n  });\n};\nupdBadge();\napplyAll();\n})();\n"


def _annot_load_all():
    try:
        with open(ANNOT_PATH, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _annot_get(key):
    doc = _annot_load_all().get(key) or {}
    return {"hl": doc.get("hl") or [], "cm": doc.get("cm") or []}


def _annot_put(key, hl, cm):
    hl = [x for x in (hl or [])
          if isinstance(x, dict) and x.get("id")][:200]
    cm = [x for x in (cm or [])
          if isinstance(x, dict) and x.get("id")][:500]
    with _ANNOT_LOCK:
        store = _annot_load_all()
        if hl or cm:
            store[key] = {"hl": hl, "cm": cm}
        else:
            store.pop(key, None)
        if len(store) > 3000:
            for k in list(store)[:len(store) - 3000]:
                store.pop(k, None)
        tmp = ANNOT_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(store, f, ensure_ascii=False)
        os.replace(tmp, ANNOT_PATH)


_ANNOT_HASH_JS = (
    "<script>(function(){"
    "var h=location.hash||'';"
    "if(h.indexOf('#hl-')!==0)return;"
    "var id=h.slice(4),n=0;"
    "var t=setInterval(function(){n++;"
    "var m=document.querySelector('mark[data-hid=\"'+id+'\"]');"
    "if(m){clearInterval(t);"
    "m.scrollIntoView({block:'center'});"
    "m.classList.add('flash');"
    "setTimeout(function(){m.classList.remove('flash');},1500);}"
    "else if(n>25){clearInterval(t);}},200);"
    "})();</script>")


def _annot_script(key, doc_mode, data):
    boot = ("<script>window.ANNOT_KEY=" + json.dumps(key or "") +
            ";window.ANNOT_DOC=" + ("true" if doc_mode else "false") +
            ";window.ANNOT_DATA=" +
            json.dumps(data or {"hl": [], "cm": []},
                       ensure_ascii=False) + ";</script>")
    out = ("<style>" + _ANNOT_CSS + "</style>" + boot +
           "<script>" + _ANNOT_JS + "</script>")
    if doc_mode:
        # 从收藏「划线」分类点进来（URL 带 #hl-<id>）时，等划线标记
        # 套上后自动滚到该处并闪一下，找不到就静默放弃
        out += _ANNOT_HASH_JS
    return out


def _annot_doc_inject(rel):
    return _annot_script(rel, True, _annot_get(rel)).encode("utf-8")


# ---------------- v97：右键菜单（muse 池＋页面菜单）＋页内搜索 ----------------
# /view 里右键一律拦下、不弹系统菜单：在表格的股票行上弹 muse
# 菜单（灰字股票名＋代码一行＋六项），其余任何位置弹页面菜单
# （后退/重新加载/整页添加两项）。muse 菜单点了调 /addmuse，
# 服务端直接把代码写进东财经典版的自选股文件 SelfStocks_v1.plist
# 的 muse 组（v92 改：不再经 Hammerspoon 点界面）。东财只在启动
# 时读该文件，所以写完要重启东财才可见，toast 如实写明；已在池
# 里的回 exists、不动文件。
# v93 加：整表/整页的「添加并重启东财」项（写完有新增且东财在
# 运行时，服务端后台自动退出＋重开东财，立即生效）；「清空 muse
# 池」项（开菜单时查 /addmuse-status 显示现只数，两步确认防误清）；
# 非股票行的页面菜单（替掉 WebKit 英文默认菜单）。
# v94 加：页面菜单单独一项「重启东财」（调 /addmuse-restart，
# 只重启不写文件，让之前写入的自选立即生效）。
# v95 加：页内搜索条（_FINDBAR_JS，随 /view 注入、旧文件同样
# 生效）：壳是 hs.webview、没有原生查找 UI，Cmd+F 按了没反应；
# 改由注入脚本接管 Cmd/Ctrl+F，右上角小条＋window.find 原生
# 高亮跳转，计数自走文本节点、不改报告 DOM。
# v96 改：👁 理由浮层 .rsn-pop 字号放大（/view shim 的 ensurePop
# 与转换器 md_to_html_email.py 同步改）：15px→17px、行高
# 1.7→1.75、最大宽 440px→480px、定位钳制常数 452→492。
# v97 改：/shell 自愈误判修复——窗口切回前台时 WebView 内容进程
# 还在恢复，focus/visibilitychange 立即探活会瞬时抛错、把活帧
# 误判死帧并整页重载（用户实感：每次切回卡 1–2 秒转圈）。改：
# focus/visibility 触发先合并延迟 1500ms 再探活；healFrame 判死
# 后不立即换帧，900ms 复探、两次判死才 replaceFrame。真死页
# （白屏/about:blank/动作页）照样自愈，只晚不到 1 秒。
_MUSEPOOL_JS = r"""
(function(){
  var menu = null, toast = null, toastTimer = null, cur = null;
  var curTableCodes = [], curPageCodes = [];
  var clearArmed = false, curMuseCount = null;
  function linkInfo(a){
    var h = a.getAttribute("href") || "";
    var m = h.match(/emjump\?code=(\d{6})/) ||
            h.match(/jumpStock\(["']?(\d{6})/) ||
            h.match(/\/jump\?code=(\d{6})/);
    var code = m ? m[1] : (a.getAttribute("data-code") || "");
    if (!/^\d{6}$/.test(code)) return null;
    return {code: code, name: (a.textContent || "").trim()};
  }
  function rowStock(tr){
    var as = tr.querySelectorAll("a");
    for (var i = 0; i < as.length; i++){
      var info = linkInfo(as[i]);
      if (info) return info;
    }
    var dc = tr.querySelector("[data-code]");
    if (dc){
      var c = dc.getAttribute("data-code") || "";
      if (/^\d{6}$/.test(c))
        return {code: c, name: (dc.textContent || "").trim()};
    }
    return null;
  }
  function stockOf(t){
    if (!t || !t.closest) return null;
    var tr = t.closest("tr");
    if (!tr || !tr.closest("table")) return null;
    return rowStock(tr);
  }
  function codesIn(root){
    var seen = {}, out = [];
    var trs = root.querySelectorAll("tr");
    for (var i = 0; i < trs.length; i++){
      var info = rowStock(trs[i]);
      if (info && !seen[info.code]){ seen[info.code] = 1; out.push(info.code); }
    }
    return out;
  }
  function hideMenu(){
    if (menu) menu.style.display = "none";
    cur = null; curTableCodes = []; curPageCodes = [];
    resetClearItem();
  }
  function resetClearItem(){
    clearArmed = false; curMuseCount = null;
    if (!menu) return;
    var it = menu.querySelector("#musepool-clear");
    if (it){ it.textContent = "清空 muse 池"; it.style.color = ""; }
  }
  // muse 菜单与页面菜单共用一个容器：每次打开按场景重拼 innerHTML
  // 并重绑事件，两个菜单永不同时出现。
  function ensureMenu(){
    if (menu) return menu;
    menu = document.createElement("div");
    menu.id = "musepool-menu";
    menu.setAttribute("style", "position:fixed;display:none;"
      + "background:#fff;border:1px solid #d9d9d9;border-radius:10px;"
      + "box-shadow:0 8px 30px rgba(0,0,0,.28);padding:6px;"
      + "z-index:999999;font-size:14px;color:#222;min-width:168px;");
    document.body.appendChild(menu);
    return menu;
  }
  function bindHover(it){
    it.addEventListener("mouseenter", function(){
      it.style.background = "#f0f5fb"; });
    it.addEventListener("mouseleave", function(){
      it.style.background = ""; });
  }
  function bindItem(id, fn){
    var it = menu.querySelector(id);
    if (!it) return;
    bindHover(it);
    it.addEventListener("click", function(){
      var s = cur, tc = curTableCodes, pc = curPageCodes;
      hideMenu();
      fn(s, tc, pc);
    });
  }
  function buildStockMenu(){
    menu.innerHTML =
      '<div id="musepool-head" style="padding:4px 10px 6px;'
      + 'color:#8a99ab;font-size:12px;"></div>'
      + '<div id="musepool-add" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">添加到 muse 池</div>'
      + '<div id="musepool-addtable" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">整表添加到 muse 池</div>'
      + '<div id="musepool-addpage" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">整页添加到 muse 池</div>'
      + '<div id="musepool-addtable-r" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">整表添加并重启东财</div>'
      + '<div id="musepool-addpage-r" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">整页添加并重启东财</div>'
      + '<div id="musepool-clear" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">清空 muse 池</div>';
    bindItem("#musepool-add", function(s){
      if (s) launchAdd(s); });
    bindItem("#musepool-addtable", function(s, tc){
      if (tc && tc.length) launchBatch(tc, "整表", false); });
    bindItem("#musepool-addpage", function(s, tc, pc){
      if (pc && pc.length) launchBatch(pc, "整页", false); });
    bindItem("#musepool-addtable-r", function(s, tc){
      if (tc && tc.length) launchBatch(tc, "整表", true); });
    bindItem("#musepool-addpage-r", function(s, tc, pc){
      if (pc && pc.length) launchBatch(pc, "整页", true); });
    // 清空是两步确认：第一击只把本项变红字确认文案（菜单不关），
    // 第二击才真调 /addmuse-clear；菜单关掉即复位、什么都不发生。
    var clearIt = menu.querySelector("#musepool-clear");
    bindHover(clearIt);
    clearIt.addEventListener("click", function(){
      if (!clearArmed){
        clearArmed = true;
        clearIt.style.color = "#c0392b";
        clearIt.textContent = (curMuseCount !== null)
          ? ("确认清空 muse 池（" + curMuseCount + " 只）？")
          : "确认清空？点此真清";
        return;
      }
      hideMenu();
      launchClear();
    });
  }
  function buildPageMenu(){
    var n = curPageCodes.length;
    var dis = (n === 0)
      ? 'color:#b5b5b5;cursor:default;' : 'cursor:pointer;';
    menu.innerHTML =
      '<div id="musepool-back" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">后退</div>'
      + '<div id="musepool-reload" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">重新加载</div>'
      + '<div id="musepool-restartonly" style="padding:7px 10px;'
      + 'border-radius:6px;cursor:pointer;">重启东财</div>'
      + '<div style="border-top:1px solid #e8e8e8;'
      + 'margin:5px 4px;"></div>'
      + '<div id="musepool-padd" style="padding:7px 10px;'
      + 'border-radius:6px;' + dis + '">添加整页股票进 muse 池（共 '
      + n + ' 只）</div>'
      + '<div id="musepool-padd-r" style="padding:7px 10px;'
      + 'border-radius:6px;' + dis + '">整页添加并重启东财（共 '
      + n + ' 只）</div>';
    bindItem("#musepool-back", function(){ history.back(); });
    bindItem("#musepool-reload", function(){ location.reload(); });
    bindItem("#musepool-restartonly", function(){
      launchRestartOnly(); });
    if (n > 0){
      bindItem("#musepool-padd", function(s, tc, pc){
        if (pc && pc.length) launchBatch(pc, "整页", false); });
      bindItem("#musepool-padd-r", function(s, tc, pc){
        if (pc && pc.length) launchBatch(pc, "整页", true); });
    }
    // M=0 时两项灰字、无悬停、点击无处理（事件冒泡到文档层也因
    // 点在菜单内而不关菜单），纯粹 no-op。
  }
  function showToast(txt){
    if (!toast){
      toast = document.createElement("div");
      toast.id = "musepool-toast";
      toast.setAttribute("style", "position:fixed;left:50%;"
        + "bottom:34px;transform:translateX(-50%);"
        + "background:rgba(31,58,95,.96);color:#fff;font-size:15px;"
        + "padding:10px 22px;border-radius:20px;"
        + "box-shadow:0 6px 24px rgba(0,0,0,.35);z-index:1000000;"
        + "display:none;white-space:nowrap;");
      document.body.appendChild(toast);
    }
    toast.textContent = txt;
    toast.style.display = "block";
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(function(){
      toast.style.display = "none"; }, 2500);
  }
  function launchAdd(s){
    fetch("/addmuse?code=" + encodeURIComponent(s.code)
      + "&name=" + encodeURIComponent(s.name || ""))
    .then(function(r){
      if (!r.ok) throw new Error("bad");
      return r.text();
    }).then(function(t){
      t = (t || "").replace(/\s+/g, "");
      if (t === "added")
        showToast("已写入 muse 池：" + s.name + " " + s.code
          + "（重启东财后可见）");
      else if (t === "added_restart")
        showToast("已写入 muse 池：" + s.name + " " + s.code
          + "，东财重启中");
      else if (t === "exists")
        showToast(s.name + " " + s.code + " 已在 muse 池中");
      else
        showToast("写入 muse 池失败");
    }).catch(function(){ showToast("写入 muse 池失败"); });
  }
  function launchBatch(codes, scope, restart){
    var url = "/addmuse-batch?codes=" + encodeURIComponent(codes.join(","));
    if (restart) url += "&restart=1";
    fetch(url)
    .then(function(r){
      if (!r.ok) throw new Error("bad");
      return r.json();
    }).then(function(j){
      if (j.added > 0){
        var tail = (restart && j.restart) ? "，东财重启中"
          : "（重启东财后可见）";
        showToast(scope + "写入 muse 池：新增 " + j.added
          + " 只 · 已在池中 " + j.exists + " 只" + tail);
      }
      else {
        // v94：全已在池时若服务端真发起了重启（点了重启变体且
        // 东财在运行），toast 带上「东财重启中」；否则原文案。
        var tail2 = (restart && j.restart) ? "，东财重启中" : "";
        showToast(scope + " " + j.total + " 只都已在 muse 池中"
          + tail2);
      }
    }).catch(function(){ showToast(scope + "写入 muse 池失败"); });
  }
  function launchClear(){
    fetch("/addmuse-clear")
    .then(function(r){
      if (!r.ok) throw new Error("bad");
      return r.json();
    }).then(function(j){
      if (j.cleared > 0)
        showToast("已清空 muse 池：移除 " + j.cleared
          + " 只（重启东财后可见）");
      else
        showToast("muse 池已经是空的");
    }).catch(function(){ showToast("清空 muse 池失败"); });
  }
  function launchRestartOnly(){
    // v94：页面菜单单独「重启东财」：只重启、不写自选文件，让
    // 之前写入的票生效。东财没开着时服务端回 restarting=false。
    fetch("/addmuse-restart")
    .then(function(r){
      if (!r.ok) throw new Error("bad");
      return r.json();
    }).then(function(j){
      if (j.restarting)
        showToast("东财重启中，几秒后回来");
      else
        showToast("东财没开着，无需重启");
    }).catch(function(){ showToast("重启东财失败"); });
  }
  document.addEventListener("contextmenu", function(e){
    // /view 里右键一律拦下：股票行弹 muse 菜单，其余位置弹页面
    // 菜单，永不出现 WebKit 英文默认菜单。
    e.preventDefault();
    var s = stockOf(e.target);
    curPageCodes = codesIn(document);
    var m = ensureMenu();
    if (s){
      cur = s;
      var tr0 = e.target.closest("tr");
      var tbl = tr0 ? tr0.closest("table") : null;
      curTableCodes = tbl ? codesIn(tbl) : [s.code];
      buildStockMenu();
      m.querySelector("#musepool-head").textContent =
        (s.name ? s.name + " " : "") + s.code;
      m.querySelector("#musepool-addtable").textContent =
        "整表添加到 muse 池（共 " + curTableCodes.length + " 只）";
      m.querySelector("#musepool-addpage").textContent =
        "整页添加到 muse 池（共 " + curPageCodes.length + " 只）";
      m.querySelector("#musepool-addtable-r").textContent =
        "整表添加并重启东财（共 " + curTableCodes.length + " 只）";
      m.querySelector("#musepool-addpage-r").textContent =
        "整页添加并重启东财（共 " + curPageCodes.length + " 只）";
      resetClearItem();
      // 查 muse 池现只数，给「清空 muse 池」项标上（现 C 只）；
      // 查不到就保持无计数文案，不挡菜单使用。
      fetch("/addmuse-status")
      .then(function(r){
        if (!r.ok) throw new Error("bad");
        return r.json();
      }).then(function(j){
        if (menu.style.display === "none" || clearArmed) return;
        var clearEl = m.querySelector("#musepool-clear");
        if (!clearEl) return;
        curMuseCount = j.count;
        clearEl.textContent = "清空 muse 池（现 " + j.count + " 只）";
      }).catch(function(){});
    } else {
      cur = null; curTableCodes = [];
      buildPageMenu();
    }
    m.style.display = "block";
    var vw = window.innerWidth || document.documentElement.clientWidth;
    var vh = window.innerHeight || document.documentElement.clientHeight;
    var x = e.clientX, y = e.clientY;
    var w = m.offsetWidth, h = m.offsetHeight;
    if (x + w > vw - 8) x = Math.max(8, vw - w - 8);
    if (y + h > vh - 8) y = Math.max(8, vh - h - 8);
    m.style.left = x + "px"; m.style.top = y + "px";
  });
  document.addEventListener("click", function(e){
    if (menu && menu.style.display !== "none" &&
        !menu.contains(e.target)) hideMenu();
  }, true);
  document.addEventListener("keydown", function(e){
    if (e.key === "Escape" || e.keyCode === 27) hideMenu();
  });
  document.addEventListener("scroll", hideMenu, true);
  window.addEventListener("blur", hideMenu);
})();
"""


def _musepool_inject(rel):
    return ("<script>" + _MUSEPOOL_JS + "</script>").encode("utf-8")


# ---------------- v95：/view 页内搜索条 ----------------
# 壳（hs.webview／WKWebView）没有原生查找 UI，Cmd+F 按下去没
# 任何反应。注入一段脚本接管 Cmd+F／Ctrl+F：右上角固定小条
# （输入框＋「共 N 处」＋上一个／下一个／关闭），默认隐藏。
# 跳转高亮一律用 window.find 的原生选区高亮，绝不往报告 DOM
# 里包 <mark>；计数自己用 TreeWalker 走文本节点数（跳过
# SCRIPT/STYLE/NOSCRIPT 与注入自己的搜索条/菜单/toast，免得
# 把界面文字算进报告命中）。Esc 关闭并清掉原生选区。
_FINDBAR_JS = r"""
(function(){
  var bar = null, input = null, countEl = null;
  function inInjected(node){
    var p = node.parentNode;
    while (p && p !== document.body){
      if (p.id === "muse-findbar" || p.id === "musepool-menu" ||
          p.id === "musepool-toast")
        return true;
      p = p.parentNode;
    }
    return false;
  }
  function countMatches(q){
    var needle = q.toLowerCase(), total = 0;
    var walker = document.createTreeWalker(document.body,
      NodeFilter.SHOW_TEXT, {
        acceptNode: function(node){
          var p = node.parentNode;
          if (!p) return NodeFilter.FILTER_REJECT;
          var tag = p.nodeName;
          if (tag === "SCRIPT" || tag === "STYLE" ||
              tag === "NOSCRIPT")
            return NodeFilter.FILTER_REJECT;
          if (inInjected(node)) return NodeFilter.FILTER_REJECT;
          return NodeFilter.FILTER_ACCEPT;
        }
      });
    var node;
    while ((node = walker.nextNode())){
      var text = node.nodeValue.toLowerCase();
      var idx = text.indexOf(needle);
      while (idx !== -1){
        total++;
        idx = text.indexOf(needle, idx + needle.length);
      }
    }
    return total;
  }
  function updateCount(){
    var q = input.value;
    if (!q){ countEl.textContent = ""; return; }
    countEl.textContent = "共 " + countMatches(q) + " 处";
  }
  function doFind(backwards){
    var q = input.value;
    if (!q) return;
    // 搜索条自身的文本也在文档里，window.find 会把输入框中
    // 的查询词当成一处命中：回绕时会「找到」输入框自己、
    // 页面里根本没有的词也会报命中。查找期间先把搜索条
    // 隐藏（display:none 的内容不参与查找）、找完立即恢复
    // （同步执行、无可见闪烁）。不能靠清空输入框：输入框
    // 聚焦时清值会把选区锚点一起弄坏、查找结果落不住。
    bar.style.display = "none";
    try {
      var ok = false;
      try { ok = window.find(q, false, backwards, true); }
      catch (e) { ok = false; }
      if (ok) return;
      // 已到文末/文首：把选区折叠到文首（向后找）或文末
      // （向前找）再找一次，实现回绕。
      var sel = window.getSelection();
      if (sel){
        var r = document.createRange();
        if (backwards){
          r.selectNodeContents(document.body);
          r.collapse(false);
        } else {
          r.setStart(document.body, 0);
          r.collapse(true);
        }
        sel.removeAllRanges();
        sel.addRange(r);
      }
      try { window.find(q, false, backwards, true); } catch (e) {}
    } finally {
      bar.style.display = "flex";
      input.focus();
    }
  }
  function openBar(){
    ensureBar();
    bar.style.display = "flex";
    input.focus();
    input.select();
    updateCount();
  }
  function closeBar(){
    if (!bar) return;
    bar.style.display = "none";
    var sel = window.getSelection();
    if (sel) sel.removeAllRanges();
  }
  function btnStyle(){
    return "border:1px solid #d9d9d9;background:#fff;"
      + "border-radius:6px;padding:5px 9px;font-size:13px;"
      + "color:#222;cursor:pointer;";
  }
  function ensureBar(){
    if (bar) return bar;
    var st = document.createElement("style");
    st.textContent =
      "@media print{#muse-findbar{display:none!important}}";
    document.head.appendChild(st);
    bar = document.createElement("div");
    bar.id = "muse-findbar";
    bar.setAttribute("style", "position:fixed;top:12px;right:12px;"
      + "display:none;align-items:center;gap:6px;"
      + "background:#fff;border:1px solid #d9d9d9;"
      + "border-radius:10px;box-shadow:0 8px 30px rgba(0,0,0,.28);"
      + "padding:6px 8px;z-index:1000001;font-size:13px;"
      + "color:#222;font-family:-apple-system,BlinkMacSystemFont,"
      + "'PingFang SC',sans-serif;");
    bar.innerHTML =
      '<input id="muse-find-input" type="text" '
      + 'placeholder="页内搜索" autocomplete="off" '
      + 'style="border:1px solid #d9d9d9;border-radius:6px;'
      + 'padding:5px 8px;font-size:13px;width:168px;outline:none;'
      + 'color:#222;">'
      + '<span id="muse-find-count" style="color:#8a99ab;'
      + 'min-width:54px;text-align:center;white-space:nowrap;">'
      + '</span>'
      + '<button id="muse-find-prev" type="button" style="'
      + btnStyle() + '">上一个</button>'
      + '<button id="muse-find-next" type="button" style="'
      + btnStyle() + '">下一个</button>'
      + '<button id="muse-find-close" type="button" style="'
      + btnStyle() + '">×</button>';
    document.body.appendChild(bar);
    input = bar.querySelector("#muse-find-input");
    countEl = bar.querySelector("#muse-find-count");
    input.addEventListener("input", updateCount);
    input.addEventListener("keydown", function(e){
      if (e.key === "Enter"){
        e.preventDefault();
        doFind(e.shiftKey);
      } else if (e.key === "Escape" || e.keyCode === 27){
        e.preventDefault();
        e.stopPropagation();
        closeBar();
      }
    });
    bar.querySelector("#muse-find-next").addEventListener("click",
      function(){ doFind(false); input.focus(); });
    bar.querySelector("#muse-find-prev").addEventListener("click",
      function(){ doFind(true); input.focus(); });
    bar.querySelector("#muse-find-close").addEventListener("click",
      function(){ closeBar(); });
    // 搜索条内的右键不冒泡给页面的 muse 右键菜单（文档级监听
    // 在冒泡阶段，条内先截停即可）；原生输入菜单（粘贴等）保留。
    bar.addEventListener("contextmenu", function(e){
      e.stopPropagation();
    });
    return bar;
  }
  if (document.body) ensureBar();
  else document.addEventListener("DOMContentLoaded", ensureBar);
  document.addEventListener("keydown", function(e){
    var mod = e.metaKey || e.ctrlKey;
    if (mod && (e.key === "f" || e.key === "F" || e.keyCode === 70)){
      e.preventDefault();
      openBar();
      return;
    }
    if ((e.key === "Escape" || e.keyCode === 27) && bar &&
        bar.style.display !== "none")
      closeBar();
  });
})();
"""


def _findbar_inject(rel):
    return ("<script>" + _FINDBAR_JS + "</script>").encode("utf-8")


# ---------------- v93：/addmuse 服务端直写东财自选文件 ----------------
# （v92 建；v93 加 &restart=1 写完自动重启东财、/addmuse-status
# 查 muse 现只数、/addmuse-clear 清空 muse 组，见文末端点处。
# v94 加 /addmuse-restart：只重启东财、不写文件。）
# 东财经典版（com.emmac.mac）的自选股存在
# ~/Library/Containers/com.emmac.mac/Data/Library/Application Support/
# EastMoney/config/user/<账号>/SelfStocks_v1.plist（XML plist，顶层是
# 组字典列表 {groupId, groupName, groupVersion, selfStocks}，
# selfStocks 是「市场:代码;…」串，市场 1=沪（含 688）、0=深/北交）。
# 写入 muse 组：定位含 muse 组且 mtime 最新的账号文件，缺的追加、
# groupVersion +1、滚动备份后原子替换；东财只在启动时读该文件，
# 故写入后要重启东财才可见（已实测运行中改文件不丢、重启后生效）。
_MUSE_PLIST_USER_REL = os.path.join(
    "Library", "Containers", "com.emmac.mac", "Data", "Library",
    "Application Support", "EastMoney", "config", "user")
_MUSE_ADDS_LOG = os.path.join(APP_DIR, "muse-adds.jsonl")
_MUSE_WRITE_LOCK = threading.Lock()


def _muse_locate():
    """返回 (path, data)：含 muse 组的 SelfStocks_v1.plist 里最新的一份。"""
    base = os.path.join(os.path.expanduser("~"), _MUSE_PLIST_USER_REL)
    try:
        accounts = sorted(os.listdir(base))
    except OSError:
        return None, None
    best = None
    for acc in accounts:
        path = os.path.join(base, acc, "SelfStocks_v1.plist")
        if not os.path.isfile(path):
            continue
        try:
            with open(path, "rb") as fh:
                data = plistlib.load(fh)
            mt = os.path.getmtime(path)
        except Exception:
            continue
        if not isinstance(data, list):
            continue
        if any(isinstance(g, dict) and g.get("groupName") == "muse"
               for g in data):
            if best is None or mt > best[0]:
                best = (mt, path, data)
    if best is None:
        return None, None
    return best[1], best[2]


def _muse_entry(code):
    return ("1" if code.startswith("6") else "0") + ":" + code


def _muse_log_record(code, name, result, batch=False, restart=False):
    rec = {"ts": datetime.now(LOCAL_TZ).strftime("%Y-%m-%d %H:%M:%S"),
           "code": code, "name": name, "result": result}
    if batch:
        rec["batch"] = True
    if restart:
        rec["restart"] = True
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        with open(_MUSE_ADDS_LOG, "a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    except OSError:
        pass


# ---------------- v93：东财经典版自动重启 ----------------
# 「添加并重启东财」：写完文件后把经典版退出再重开，它启动时重读
# SelfStocks_v1.plist，新加的票立即在 muse 组里可见。重启在后台
# 线程做、不挡 HTTP 响应；已在重启中的重复请求合并为一次。
_EM_APP_NAME = "东方财富经典版"
_EM_RESTART_LOCK = threading.Lock()
_EM_RESTART_IN_FLIGHT = {"on": False}


def _em_running():
    """东财经典版是否在运行：优先 osascript 问 System Events，
    不可用/出错时退 pgrep 按名查；再失败一律 False。"""
    try:
        r = subprocess.run(
            ["osascript", "-e",
             'tell application "System Events" to '
             '(exists process "东方财富经典版")'],
            capture_output=True, text=True, timeout=5)
        return r.stdout.strip() == "true"
    except Exception:
        pass
    try:
        r = subprocess.run(["pgrep", "-f", "东方财富经典版"],
                           capture_output=True, timeout=5)
        return r.returncode == 0
    except Exception:
        return False


def _em_restart_async():
    """后台重启东财经典版；已有一轮在跑则合并（回 False 不重复启）。
    退出等满 12 秒还不退就放弃（绝不强杀），回主线程只管返回是否
    成功发起。"""
    with _EM_RESTART_LOCK:
        if _EM_RESTART_IN_FLIGHT["on"]:
            return False
        _EM_RESTART_IN_FLIGHT["on"] = True

    def _run():
        try:
            subprocess.run(["osascript", "-e",
                            'quit app "东方财富经典版"'],
                           capture_output=True, timeout=10)
            deadline = time.time() + 12
            while time.time() < deadline and _em_running():
                time.sleep(0.5)
            if _em_running():
                log("muse 池：东财 12 秒内未退出，放弃自动重启")
                return
            subprocess.Popen(["open", "-a", "东方财富经典版"])
            log("muse 池：已自动重启东财经典版")
        except Exception as exc:
            log(f"muse 池：自动重启东财失败：{exc}")
        finally:
            with _EM_RESTART_LOCK:
                _EM_RESTART_IN_FLIGHT["on"] = False

    threading.Thread(target=_run, daemon=True).start()
    return True


def _muse_backup_plist(path):
    """写自选文件前备份：滚动份 .bak-addmuse + 带日期历史份
    .bak-YYYYMMDD（每日首写留，防滚动份被坏数据覆盖，
    2026-12-18 v119 闪退教训）。"""
    try:
        with open(path, "rb") as fh:
            raw = fh.read()
        with open(path + ".bak-addmuse", "wb") as fh:
            fh.write(raw)
        dated = path + ".bak-" + datetime.now(LOCAL_TZ).strftime("%Y%m%d")
        if not os.path.exists(dated):
            with open(dated, "wb") as fh:
                fh.write(raw)
    except OSError:
        pass


def _muse_add_codes(items, batch=False, restart=False, group_name="muse"):
    """items: [(code, name), ...]（已校验、去重）。把 muse 组里缺的
    一次写入（版本号只 +1；全已存在则不碰文件）。restart=True 且
    东财在运行，才在写完后发起后台重启：单只须本次真有新增，
    批量（v94）不论新增与否——点了重启变体就重启。返回
    (added_codes, exists_codes, restart_triggered)；定位不到
    自选文件返回 None。"""
    with _MUSE_WRITE_LOCK:
        path, data = _muse_locate()
        group = None
        if data is not None:
            for g in data:
                if isinstance(g, dict) and g.get("groupName") == group_name:
                    group = g
                    break
            if group is None and data is not None:
                # v104（2026-12-16）：m2 组不存在则新建（黄线/买点专用）
                gid = max([int(g.get("groupId", 0)) for g in data
                           if isinstance(g, dict)] + [0]) + 1
                group = {"groupId": gid, "groupName": group_name,
                         "groupVersion": 1, "selfStocks": ""}
                data.append(group)
        if path is None or group is None:
            for code, name in items:
                _muse_log_record(code, name, "error", batch)
            return None
        ss = group.get("selfStocks") or ""
        have = set(p for p in ss.split(";") if p)
        added, exists = [], []
        for code, name in items:
            if _muse_entry(code) in have:
                exists.append(code)
            else:
                added.append(code)
        if added:
            new_ss = ss
            for code in added:
                entry = _muse_entry(code)
                if not new_ss:
                    new_ss = entry
                elif new_ss.endswith(";"):
                    new_ss += entry + ";"
                else:
                    new_ss += ";" + entry
            group["selfStocks"] = new_ss
            try:
                gv = int(group.get("groupVersion", 0))
            except (TypeError, ValueError):
                gv = 0
            group["groupVersion"] = gv + 1
            _muse_backup_plist(path)
            tmp = path + ".tmp-addmuse"
            with open(tmp, "wb") as fh:
                plistlib.dump(data, fh, fmt=plistlib.FMT_XML)
            os.replace(tmp, path)
        triggered = False
        # v94：批量（整表/整页）点了「添加并重启」就是要点重启，
        # 即使全已在池（added=0）也照重启，让东财重读自选文件；
        # 单只仍维持 v93 规则（真有新增才重启）。
        if restart and (batch or added) and _em_running():
            triggered = _em_restart_async()
        names = dict(items)
        for code in added:
            _muse_log_record(code, names.get(code, ""), "added", batch,
                             restart=triggered)
        for code in exists:
            _muse_log_record(code, names.get(code, ""), "exists", batch,
                             restart=triggered)
        return added, exists, triggered


def _muse_add_one(code, name, restart=False):
    """单只添加，返回 (result, restart_triggered)，result 为
    "added"/"exists"；定位不到自选文件返回 None。"""
    r = _muse_add_codes([(code, name)], batch=False, restart=restart)
    if r is None:
        return None
    added, _exists, triggered = r
    return ("added" if added else "exists"), triggered


def _muse_group(data, group_name="muse"):
    if data is None:
        return None
    for g in data:
        if isinstance(g, dict) and g.get("groupName") == group_name:
            return g
    return None


def _muse_count_of(group):
    ss = group.get("selfStocks") or ""
    return len([p for p in ss.split(";") if p])


def _muse_status_count():
    """muse 组当前只数；定位不到自选文件返回 None。"""
    _path, data = _muse_locate()
    group = _muse_group(data)
    if group is None:
        return None
    return _muse_count_of(group)


def _muse_clear(group_name="muse"):
    """清空 muse 组（selfStocks 置空串）：非空才落盘（版本号 +1、
    滚动备份＋原子替换，与添加同一套路）。返回清掉的只数；
    定位不到自选文件返回 None。"""
    with _MUSE_WRITE_LOCK:
        path, data = _muse_locate()
        group = _muse_group(data, group_name)
        if path is None or group is None:
            return None
        cleared = _muse_count_of(group)
        if cleared:
            group["selfStocks"] = ""
            try:
                gv = int(group.get("groupVersion", 0))
            except (TypeError, ValueError):
                gv = 0
            group["groupVersion"] = gv + 1
            _muse_backup_plist(path)
            tmp = path + ".tmp-addmuse"
            with open(tmp, "wb") as fh:
                plistlib.dump(data, fh, fmt=plistlib.FMT_XML)
            os.replace(tmp, path)
        rec = {"ts": datetime.now(LOCAL_TZ).strftime("%Y-%m-%d %H:%M:%S"),
               "clear": True, "cleared": cleared}
        try:
            os.makedirs(APP_DIR, exist_ok=True)
            with open(_MUSE_ADDS_LOG, "a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        except OSError:
            pass
        return cleared


_MUSE_STRONG_STATE = os.path.join(APP_DIR, "muse-strong-state.json")


_MUSE_SUBJECTS = ("集中竞价选股", "盘中滚动", "四线八份", "尾盘选股",
                  "买点型选股", "黄线回收", "竞价超预期")
_MUSE_SKIP_SECTIONS = ("观察", "卡红线", "状态更新", "长上影",
                       "大面", "下一观察点", "证伪方向",
                       "方向强度总表", "盘面广度", "复盘")
_MUSE_TAKE_SECTIONS = ("正式", "走强名单", "买点型选股", "黄线回收选股",
                       "超预期平开", "探底回升", "深水低开", "纪律", "专家", "趋势",
                       "core", "核心", "名单")


def _extract_chengjie_codes(html):
    """v123（2026-12-19 用户定）：买点型选股表「买点类型」列
    精确为「承接型」或「低吸型·下杀收回」（已过量能门正式票；
    未过门行标注带「（提示）」不收）的行，取其 emjump 代码。
    这类回踩承接票走额外通道动态进 m1+m2：守 MA5 留池
    （可回踩黄线下），破 MA5 踢且不自动回池，须新报告
    重新承接确认才再进。"""
    out = []
    for row in re.split(r"<tr[\s>]", html):
        if ">承接型<" not in row and ">低吸型·下杀收回<" not in row:
            continue
        m = re.search(r"emjump\?code=(\d{6})", row)
        if m and m.group(1) not in out:
            out.append(m.group(1))
    return out


def _auto_muse_lists(html_texts, date_s, subject):
    """v104（2026-12-16 用户定「所有的」）：竞价/滚动/八份/尾盘/
    买点/黄线/超预期报告的正式名单（含走强名单）代码自动写入
    muse 分组本地文件，他重启经典版可见。同日追加去重、隔日
    首写先清空。按段标题取舍：观察/深水/大面/长上影池等非正式
    段不收。"""
    if not any(k in subject for k in _MUSE_SUBJECTS):
        return
    # 2026-12-16 用户定「这个报告里所有的」：白名单报告里出现的
    # 全部个股都进池，不再按段取舍（大面点名、深水、观察全收）
    codes = []
    # 2026-12-16 用户定：黄线/买点报告只收走强名单段（进 m2），
    # 其余报告全收（进 muse）
    strong_only = ("买点型选股" in subject or "黄线回收" in subject)
    for html in html_texts:
        seg = html
        if strong_only:
            idx = html.find("走强名单")
            if idx < 0:
                continue
            seg = html[idx:]
        for code in re.findall(r"emjump\?code=(\d{6})", seg):
            if code not in codes:
                codes.append(code)
    # v123 承接通道：买点型表承接型/下杀收回过门行（在走强
    # 名单段之前，须扫全文按行识别型别）
    cj_codes = []
    if "买点型选股" in subject:
        for html in html_texts:
            for code in _extract_chengjie_codes(html):
                if code not in cj_codes:
                    cj_codes.append(code)
    if not codes and not cj_codes:
        return
    state = {}
    try:
        with open(_MUSE_STRONG_STATE, encoding="utf-8") as fh:
            state = json.load(fh)
    except Exception:
        pass
    # 2026-12-16 用户定：黄线/买点报告进 m2，其余进 muse。
    # v120（2026-12-18 用户定）：m2 改动态，候选与展示分离——
    # 走强票先进 codes.m2_all 候选池，codes.m2 是双线筛选结果，
    # 由 3 分钟守护轮次镜像写入 m2 分组（掉线踢出、站回回池）。
    strong = ("买点型选股" in subject or "黄线回收" in subject)
    group_name = "m2" if strong else "muse"
    bucket_key = "m2_all" if strong else "muse"
    if state.get("date") != date_s:
        _muse_clear("muse")
        _muse_clear("m2")
        _muse_clear("m1")
        state = {"date": date_s,
                 "codes": {"muse": [], "m2": [], "m2_all": [], "m1": [],
                           "chengjie": []}}
    if isinstance(state.get("codes"), list):
        state["codes"] = {"muse": state["codes"], "m2": []}
    state.setdefault("codes", {"muse": [], "m2": []})
    # 兼容迁移：旧 state 只有 m2 时，候选池初始化为现有 m2 名单
    if "m2_all" not in state["codes"]:
        state["codes"]["m2_all"] = list(state["codes"].get("m2") or [])
    bucket = state["codes"].setdefault(bucket_key, [])
    if "重置补写" in subject:
        # 清空该组累计与文件，按本封名单重写（纠错用）
        bucket = []
        state["codes"][bucket_key] = bucket
        if strong:
            state["codes"]["m2"] = []
        _muse_clear(group_name)
    for c in codes:
        if c not in bucket:
            bucket.append(c)
    if cj_codes:
        cj_bucket = state["codes"].setdefault("chengjie", [])
        for c in cj_codes:
            if c not in cj_bucket:
                cj_bucket.append(c)
        log(f"承接通道入池候选 {len(cj_codes)} 只：{cj_codes}")
    if not strong:
        _muse_add_codes([(c, "") for c in bucket], batch=True,
                        group_name=group_name)
        threading.Thread(target=_cloud_sync,
                         args=(group_name, list(bucket)),
                         daemon=True).start()
    # strong：只入候选池，m2 分组等守护轮次（≤3 分钟）筛选后镜像
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        with open(_MUSE_STRONG_STATE, "w", encoding="utf-8") as fh:
            json.dump(state, fh)
    except OSError:
        pass


def _muse_guard_loop():
    """v104（2026-12-16）：经典版运行期间写入的 muse 分组，会被它
    退出时用内存里的旧分组覆盖回去，表现为「后面不加了」。守护
    线程每 30 秒查一次：经典版不在运行、且当日累计名单有缺，
    就补写回去；他下次打开经典版即全。"""
    while True:
        time.sleep(30)
        # 2026-12-16 用户定：收盘后不要守护。只在工作日
        # 09:00–15:10 查，盘后/周末直接睡。
        _now = datetime.now(LOCAL_TZ)
        if _now.weekday() >= 5 or not (
                (9, 0) <= (_now.hour, _now.minute) <= (15, 10)):
            continue
        try:
            with open(_MUSE_STRONG_STATE, encoding="utf-8") as fh:
                state = json.load(fh)
            today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
            if state.get("date") != today or not state.get("codes"):
                continue
            # 轻量查进程（pgrep），不用 osascript，30 秒一查可忽略
            try:
                r = subprocess.run(["pgrep", "-f", "东方财富经典版"],
                                   capture_output=True, timeout=5)
                if r.returncode == 0:
                    continue
            except Exception:
                pass
            buckets = state["codes"]
            if isinstance(buckets, list):
                buckets = {"muse": buckets}
            for gname, bucket in buckets.items():
                if gname != "muse":
                    # m1/m2 由双线守护镜像维护，m2_all 是候选池；
                    # 补写会把掉线踢出的票加回，m2_all 更不是分组名
                    continue
                if bucket:
                    _muse_add_codes([(c, "") for c in bucket],
                                    batch=True, group_name=gname)
        except Exception:
            pass


# ---------------- v118：m1 双线池（2026-12-18 用户定） ----------------
# 底池=muse 当日名单，筛现价同时站上黄线（当日均价 VWAP=
# 成交额/成交量）与 5 日线（前4日收盘+现价 MA5）的票，镜像
# 写入东财 m1 分组（本地+云同步），盘中每 3 分钟刷新、掉线移出。

_M1_MA5_CACHE = os.path.join(APP_DIR, "m1-ma5-cache.json")


def _m1_symbol(code):
    if code.startswith(("92", "43", "83", "87", "88")):
        return "bj" + code
    if code.startswith("6"):
        return "sh" + code
    return "sz" + code


def _m1_quotes(codes):
    """腾讯批量报价：{code: (现价, 成交量手, 成交额元)}。
    字段 f[3]=现价 f[6]=成交量(手) f[37]=成交额(万元)。"""
    out = {}
    for i in range(0, len(codes), 60):
        batch = codes[i:i + 60]
        url = "https://qt.gtimg.cn/q=" + ",".join(
            _m1_symbol(c) for c in batch)
        try:
            req = urllib.request.Request(
                url, headers={"User-Agent": "Mozilla/5.0"})
            opener = urllib.request.build_opener(
                urllib.request.ProxyHandler({}))
            raw = opener.open(req, timeout=15).read()
            txt = raw.decode("gbk", errors="replace")
        except Exception as exc:
            log(f"m1 报价拉取失败（{len(batch)}只）：{exc}")
            continue
        for line in txt.splitlines():
            if '="' not in line:
                continue
            sym = line.split("=")[0].replace("v_", "").strip()
            code = sym[2:]
            f = line.split('"')[1].split("~")
            if len(f) <= 37:
                continue
            try:
                price = float(f[3]); vol = float(f[6])
                amt = float(f[37]) * 1e4
            except (ValueError, IndexError):
                continue
            if price > 0:
                out[code] = (price, vol, amt)
        time.sleep(0.3)
    return out


def _m1_fetch_closes_tencent(sym, today):
    url = ("https://web.ifzq.gtimg.cn/appstock/app/fqkline/get"
           f"?param={sym},day,,,10,qfq")
    req = urllib.request.Request(
        url, headers={"User-Agent": "Mozilla/5.0"})
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler({}))
    data = json.loads(opener.open(req, timeout=10).read())
    node = (data.get("data") or {}).get(sym) or {}
    rows = node.get("qfqday") or node.get("day") or []
    hist = [r for r in rows if r and r[0] < today]
    if len(hist) >= 4:
        return [float(r[2]) for r in hist[-4:]]
    return None


def _m1_fetch_closes_sina(sym, today):
    """备源：新浪日K（不复权，除权日附近 MA5 略偏，仅兜底）。"""
    url = ("https://money.finance.sina.com.cn/quotes_service/api/"
           "json_v2.php/CN_MarketData.getKLineData"
           f"?symbol={sym}&scale=240&ma=no&datalen=10")
    req = urllib.request.Request(
        url, headers={"User-Agent": "Mozilla/5.0",
                      "Referer": "https://finance.sina.com.cn"})
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler({}))
    rows = json.loads(opener.open(req, timeout=10).read())
    hist = [r for r in rows if r.get("day", "") < today]
    if len(hist) >= 4:
        return [float(r["close"]) for r in hist[-4:]]
    return None


# v123（2026-12-18 用户定）：每轮补拉上限。v122 首轮串行拉约
# 200 只后腾讯限流、其余整批静默失败，缓存卡在 200 只，
# 缺 MA5 的票在 m2 里无限保留（翔楼新材双破仍在池）。
# 改为分轮补拉＋调用方按优先级排序（m2 候选/池内票在前），
# 腾讯失败换新浪备源，失败计数进日志。
_M1_FETCH_PER_ROUND = 60


def _m1_prev_closes(codes, today):
    """前4个交易日收盘价（不含今日）：腾讯前复权日K逐只拉，
    每日缓存到 APP_DIR/m1-ma5-cache.json，之后只补缺失。
    codes 顺序即补拉优先级，每轮至多补 _M1_FETCH_PER_ROUND 只，
    剩余下轮继续。返回 {code: [c1,c2,c3,c4]}（旧→新）；
    拉不到的不在 dict 里。"""
    cache = {}
    try:
        with open(_M1_MA5_CACHE, encoding="utf-8") as fh:
            cache = json.load(fh)
    except Exception:
        cache = {}
    if cache.get("date") != today:
        cache = {"date": today, "closes": {}}
    closes = cache.setdefault("closes", {})
    missing = [c for c in codes if c not in closes]
    todo = missing[:_M1_FETCH_PER_ROUND]
    ok = fail = 0
    for code in todo:
        sym = _m1_symbol(code)
        got = None
        for fetch in (_m1_fetch_closes_tencent,
                      _m1_fetch_closes_sina):
            try:
                got = fetch(sym, today)
            except Exception:
                got = None
            if got:
                break
            time.sleep(0.25)
        if got:
            closes[code] = got
            ok += 1
        else:
            fail += 1
        time.sleep(0.25)
    if todo:
        log(f"MA5 缓存补拉：本轮 {len(todo)} 只成功 {ok} 失败 {fail}，"
            f"缓存共 {len(closes)} 只，仍缺 {len(missing) - ok} 只")
        try:
            os.makedirs(APP_DIR, exist_ok=True)
            tmp = _M1_MA5_CACHE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(cache, fh)
            os.replace(tmp, _M1_MA5_CACHE)
        except OSError as exc:
            log(f"MA5 缓存写失败：{exc}")
    return {c: closes[c] for c in codes if c in closes}


def _m1_data_missing(code, quotes, prev_closes):
    q = quotes.get(code)
    pc = prev_closes.get(code)
    if q is None or not pc or len(pc) < 4:
        return True
    return q[1] <= 0 or q[2] <= 0


def _m1_filter(codes, quotes, prev_closes, prev_m1,
               missing_streak=None, below_ma5_streak=None):
    """纯筛选逻辑（可离线测）：站双线进、破黄线出。
    v123：报价/MA5 缺失只保留一轮防误删，连续缺失第 2 轮起
    踢出展示池（候选池不动，数据回来站双线自动回池）。
    破 MA5 两次确认（2026-12-19 用户定）：池内票现价低于
    MA5 先记一轮，连续两轮都低于才踢，站回清零（计数由
    调用方维护）；池外票低于 MA5 不新进。
    missing_streak/below_ma5_streak={code: 含本轮连续轮数}。"""
    streak = missing_streak or {}
    below = below_ma5_streak or {}
    out = []
    for code in codes:
        if _m1_data_missing(code, quotes, prev_closes):
            if code in prev_m1 and streak.get(code, 1) < 2:
                out.append(code)
            continue
        price, vol, amt = quotes[code]
        pc = prev_closes[code]
        vwap = amt / (vol * 100)
        ma5 = (sum(pc[-4:]) + price) / 5
        if price > vwap and price > ma5:
            out.append(code)
        elif (price > vwap and code in prev_m1
              and below.get(code, 1) < 2):
            out.append(code)  # 破 MA5 第一轮，待确认
    return out


def _chengjie_filter(codes, quotes, prev_closes,
                     missing_streak=None, below_ma5_streak=None):
    """承接通道留池判定（v123，可离线测）：只看 MA5——守
    5 日线留池（回踩黄线下可以），破 MA5 两次确认后踢出
    且从承接名单移除（调用方持久化返回值），站回来不
    自动回池，须新报告重新确认。缺数据连续第 2 轮踢。"""
    streak = missing_streak or {}
    below = below_ma5_streak or {}
    out = []
    for code in codes:
        if _m1_data_missing(code, quotes, prev_closes):
            if streak.get(code, 1) < 2:
                out.append(code)
            continue
        price = quotes[code][0]
        ma5 = (sum(prev_closes[code][-4:]) + price) / 5
        if price > ma5 or below.get(code, 1) < 2:
            out.append(code)
    return out


def _m1_refresh_once():
    """v118 m1 + v120 m2 双线动态池同一轮刷新：
    m1 底池=muse 名单，m2 底池=codes.m2_all 候选名单；
    报价/MA5 只拉并集一份，分别筛选后镜像写入各自组。"""
    today = datetime.now(LOCAL_TZ).strftime("%Y-%m-%d")
    try:
        with open(_MUSE_STRONG_STATE, encoding="utf-8") as fh:
            state = json.load(fh)
    except Exception:
        return
    if state.get("date") != today:
        return
    buckets = state.get("codes") or {}
    if isinstance(buckets, list):
        buckets = {"muse": buckets}
    muse_codes = list(buckets.get("muse") or [])
    # 兼容迁移：旧 state 只有 m2 时，候选池初始化为现有 m2 名单
    if "m2_all" in buckets:
        m2_all = list(buckets.get("m2_all") or [])
    else:
        m2_all = list(buckets.get("m2") or [])
    prev = {"m1": list(buckets.get("m1") or []),
            "m2": list(buckets.get("m2") or [])}
    chengjie = list(buckets.get("chengjie") or [])
    pools = {"m1": muse_codes, "m2": m2_all}
    union = list(dict.fromkeys(muse_codes + m2_all + chengjie))
    if not union:
        return
    quotes = _m1_quotes(union)
    if not quotes:
        log("m1/m2 刷新：报价全缺失，本轮跳过（保留上轮）")
        return
    # 补拉优先级：m2 候选与池内票在前，muse 底池在后（v123）
    fetch_order = list(dict.fromkeys(
        chengjie + m2_all + prev["m2"] + prev["m1"] + muse_codes))
    prev_closes = _m1_prev_closes(fetch_order, today)
    # 连续缺失轮数（v123）：数据回来清零，缺失累加，持久化到
    # state.m1_missing；报价全缺失已在上面整轮跳过、不计数。
    streak = {}
    if isinstance(state.get("m1_missing"), dict):
        streak = {c: int(n) for c, n in
                  state["m1_missing"].items()
                  if isinstance(n, (int, float))}
    # 破 MA5 连续轮数（v123 两次确认）：缺数据轮次不计数
    # 也不清零（走缺数据规则），站回 MA5 上方清零。
    below = {}
    if isinstance(state.get("m1_below_ma5"), dict):
        below = {c: int(n) for c, n in
                 state["m1_below_ma5"].items()
                 if isinstance(n, (int, float))}
    for code in union:
        if _m1_data_missing(code, quotes, prev_closes):
            streak[code] = streak.get(code, 0) + 1
        else:
            streak.pop(code, None)
            price = quotes[code][0]
            ma5 = (sum(prev_closes[code][-4:]) + price) / 5
            if price <= ma5:
                below[code] = below.get(code, 0) + 1
            else:
                below.pop(code, None)
    kicked = [c for c in prev["m1"] + prev["m2"]
              if streak.get(c, 0) >= 2]
    if kicked:
        log(f"双线池缺数据踢出（连续≥2轮）：{sorted(set(kicked))}")
    # 留池统一口径（v123，2026-12-19 用户定）：站上黄线+MA5
    # （双线通道，破黄线踢、站回自动回池），或有承接确认且
    # 守 MA5（承接通道，可回踩黄线下；破 MA5 踢且不自动
    # 回池，须新报告重新确认）。承接票额外进 m1+m2 两池。
    cj_keep = _chengjie_filter(chengjie, quotes, prev_closes,
                               streak, below)
    cj_dead = [c for c in chengjie if c not in cj_keep]
    if cj_dead:
        log(f"承接通道踢出（破MA5/缺数据）：{cj_dead}")
    results = {}
    for gname, base in pools.items():
        dual = _m1_filter(base, quotes, prev_closes,
                          set(prev[gname]), streak, below)
        results[gname] = list(dict.fromkeys(dual + cj_keep))
        # 镜像写入：先清后加（掉线移出、站回回池）；分组均为
        # 既有 muse/m1/m2，不新建组（v119 闪退教训）
        _muse_clear(gname)
        if results[gname]:
            _muse_add_codes([(c, "") for c in results[gname]],
                            batch=True, group_name=gname)
        threading.Thread(target=_cloud_sync,
                         args=(gname, list(results[gname])),
                         daemon=True).start()
    # 存回 state（重读防覆盖 _auto_muse_lists 的并发写入）
    try:
        with open(_MUSE_STRONG_STATE, encoding="utf-8") as fh:
            state = json.load(fh)
        if state.get("date") == today:
            codes = state.get("codes") or {}
            if isinstance(codes, list):
                codes = {"muse": codes}
            codes["m1"] = results["m1"]
            codes["m2"] = results["m2"]
            if "m2_all" not in codes:
                codes["m2_all"] = m2_all
            # 承接名单存回保留名单，并保留刷新期间新邮件刚
            # 确认入池的票（不在本轮旧名单里的）
            fresh = [c for c in (codes.get("chengjie") or [])
                     if c not in chengjie and c not in cj_keep]
            codes["chengjie"] = cj_keep + fresh
            state["codes"] = codes
            state["m1_missing"] = streak
            state["m1_below_ma5"] = below
            # v124：健康页显示上次刷新时间
            state["m1_last_refresh"] = datetime.now(LOCAL_TZ) \
                .strftime("%Y-%m-%d %H:%M:%S")
            with open(_MUSE_STRONG_STATE, "w", encoding="utf-8") as fh:
                json.dump(state, fh)
    except Exception as exc:
        log(f"m1/m2 状态存回失败：{exc}")
    log(f"双线池刷新：m1 底池 {len(muse_codes)} 留池 "
        f"{len(results['m1'])}；m2 候选 {len(m2_all)} 留池 "
        f"{len(results['m2'])}；承接通道 {len(cj_keep)} 只"
        f"（报价覆盖 {len(quotes)}）")


def _m1_guard_loop():
    """v118/v120：工作日 09:25–15:05 每 3 分钟刷新 m1/m2 双线池。"""
    while True:
        time.sleep(180)
        try:
            if not _load_settings().get("m1_enabled", True):
                continue
            _now = datetime.now(LOCAL_TZ)
            if _now.weekday() >= 5 or not (
                    (9, 25) <= (_now.hour, _now.minute) <= (15, 5)):
                continue
            _m1_refresh_once()
        except Exception as exc:
            log(f"m1/m2 守护异常：{exc}")


# ---------------- v104w：东财云端自选同步（myfavor 接口） ----------------
# 2026-12-16 用户定：本地写 plist 不同步云端，改调网页版自选同一
# 套接口 myfavor.eastmoney.com/v4/webouter/（appkey 为网页版公开
# 常量），Cookie 只存本机 config 的 em_cookie 字段。云端 muse/m2
# 组镜像当日累计名单：缺的加、多余的删。Cookie 过期时接口返回
# 非 0 state，记日志、本地写不受影响。
_EM_APPKEY = "e9166c7e9cdfad3aa3fd7d93b757e9b1"
_EM_BASE = "https://myfavor.eastmoney.com/v4/webouter/"


def _chrome_em_cookie():
    """v104x（2026-12-16 用户定自动获取）：从本机 Chrome 的 Cookie
    库读 eastmoney.com 登录 Cookie。Chrome 用钥匙串里的
    「Chrome Safe Storage」密钥 AES 加密，首次读取 macOS 会弹
    钥匙串授权框，点「始终允许」后不再弹。解密走系统 openssl，
    不装第三方库。读不到返回空串。"""
    try:
        import hashlib as _hl
        db = os.path.expanduser(
            "~/Library/Application Support/Google/Chrome/Default/Cookies")
        if not os.path.isfile(db):
            return ""
        key_b64 = subprocess.run(
            ["security", "find-generic-password", "-w",
             "-s", "Chrome Safe Storage"],
            capture_output=True, text=True, timeout=60).stdout.strip()
        if not key_b64:
            return ""
        key = _hl.pbkdf2_hmac("sha1", key_b64.encode(),
                              b"saltysalt", 1003, dklen=16)
        tmp = tempfile.mktemp(suffix=".db")
        shutil.copy(db, tmp)
        try:
            con = sqlite3.connect(tmp)
            rows = con.execute(
                "SELECT name, encrypted_value FROM cookies "
                "WHERE host_key LIKE '%eastmoney.com'").fetchall()
            con.close()
        finally:
            os.unlink(tmp)
        pairs = []
        for name, enc in rows:
            if not enc:
                continue
            if enc[:3] == b"v10":
                p = subprocess.run(
                    ["openssl", "enc", "-d", "-aes-128-cbc",
                     "-K", key.hex(), "-iv", (b" " * 16).hex()],
                    input=enc[3:], capture_output=True, timeout=10)
                val = p.stdout
                # 新版 Chrome 明文前 32 字节是域名 SHA256
                if len(val) > 32:
                    try:
                        val[32:].decode()
                        val = val[32:]
                    except UnicodeDecodeError:
                        pass
                val = val.decode("utf-8", "replace")
            else:
                val = enc.decode("utf-8", "replace")
            if val:
                pairs.append(f"{name}={val}")
        return "; ".join(pairs)
    except Exception as exc:
        log(f"自动取 Cookie 失败：{exc}")
        return ""


_EM_COOKIE_CACHE = {"v": "", "ts": 0}


def _em_cookie():
    cookie = (CFG or {}).get("em_cookie") or ""
    if cookie:
        return cookie
    if time.time() - _EM_COOKIE_CACHE["ts"] > 3600:
        _EM_COOKIE_CACHE["v"] = _chrome_em_cookie()
        _EM_COOKIE_CACHE["ts"] = time.time()
        if _EM_COOKIE_CACHE["v"]:
            log("已从 Chrome 自动获取东财 Cookie")
    return _EM_COOKIE_CACHE["v"]


def _em_api(path, params):
    cookie = _em_cookie()
    if not cookie:
        return None
    qs = urlencode(
        dict(params, appkey=_EM_APPKEY, cb="cb"))
    req = urllib.request.Request(
        _EM_BASE + path + "?" + qs,
        headers={"Cookie": cookie,
                 "Referer": "https://quote.eastmoney.com/zixuan/",
                 "User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        text = resp.read().decode("utf-8", "replace")
    m = re.search(r"\((.*)\)\s*;?$", text, re.S)
    return json.loads(m.group(1) if m else text)


def _cloud_sync(group_name, codes):
    """把云端 group_name 组镜像为 codes（当日累计）。无 cookie
    直接跳过；失败记日志不抛。"""
    if not _em_cookie():
        return
    try:
        r = _em_api("ggdefstkindexinfos", {})
        if not r or r.get("state") != 0:
            log(f"云端同步：取分组失败 {r}")
            return
        gid = None
        for g in r["data"]["ginfolist"]:
            if g.get("gname") == group_name:
                gid = g.get("gid")
                break
        if gid is None:
            r = _em_api("ag", {"gn": group_name})
            if not r or r.get("state") != 0:
                log(f"云端同步：建组 {group_name} 失败 {r}")
                return
            gid = (r.get("data") or {}).get("gid")
            if gid is None:
                return
        r = _em_api("gstkinfos", {"g": gid})
        have = set()
        if r and r.get("state") == 0:
            for e in (r["data"].get("stkinfolist") or []):
                sec = e.get("security") or ""
                have.add(sec.split("$")[1] if "$" in sec else sec)
        want = set(codes)
        for code in sorted(want - have):
            sc = ("1" if code.startswith("6") else "0") + "$" + code
            _em_api("as", {"g": gid, "sc": sc})
            time.sleep(0.2)
        for code in sorted(have - want):
            sc = ("1" if code.startswith("6") else "0") + "$" + code
            _em_api("ds", {"g": gid, "sc": sc})
            time.sleep(0.2)
        log(f"云端同步 {group_name}：云端 {len(want)} 只"
            f"（加 {len(want-have)} 删 {len(have-want)}）")
        # v124：健康页显示云同步上次成功时间
        try:
            _csp = os.path.join(APP_DIR, "cloud-sync-state.json")
            _cs = load_json(_csp, {}) or {}
            _now_s = datetime.now(LOCAL_TZ) \
                .strftime("%Y-%m-%d %H:%M:%S")
            _cs[group_name] = _now_s
            _cs["last"] = _now_s
            _cs["last_group"] = group_name
            with open(_csp, "w", encoding="utf-8") as fh:
                json.dump(_cs, fh)
        except Exception:
            pass
    except Exception as exc:
        log(f"云端同步 {group_name} 失败：{exc}")


def _auto_muse_strong(html_texts, date_s):
    """v104（2026-12-15 用户定）：《买点型选股+黄线回收选股》邮件
    末尾「走强名单」段的代码自动写入 muse 分组本地文件（不重启
    东财，他自己重启后可见）。muse 老规矩：同日追加去重、隔日
    首写先清空。只认走强名单标题之后的 emjump 代码，段外不收。"""
    codes = []
    for html in html_texts:
        idx = html.find("走强名单")
        if idx < 0:
            continue
        for code in re.findall(r"emjump\?code=(\d{6})", html[idx:]):
            if code not in codes:
                codes.append(code)
    if not codes:
        return
    state_date = None
    try:
        with open(_MUSE_STRONG_STATE, encoding="utf-8") as fh:
            state_date = json.load(fh).get("date")
    except Exception:
        pass
    if state_date != date_s:
        _muse_clear()
    _muse_add_codes([(c, "") for c in codes], batch=True)
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        with open(_MUSE_STRONG_STATE, "w", encoding="utf-8") as fh:
            json.dump({"date": date_s}, fh)
    except OSError:
        pass


def _em_restart_only():
    """v94：页面菜单单独「重启东财」：不碰自选文件，只把经典版
    退出重开（让之前写入的自选生效）。东财没在运行回 False；
    在运行则发起后台重启——_em_restart_async 已有一轮在跑时
    回 False 合并，但对用户而言同样是「正在重启」，一律回
    True。每次调用都往 muse-adds.jsonl 记一条 restart_only。"""
    restarting = False
    if _em_running():
        _em_restart_async()
        restarting = True
    rec = {"ts": datetime.now(LOCAL_TZ).strftime("%Y-%m-%d %H:%M:%S"),
           "restart_only": True, "restarting": restarting}
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        with open(_MUSE_ADDS_LOG, "a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    except OSError:
        pass
    return restarting


def _annot_feed_assets():
    return _annot_script("", False, None)


def render_art(src):
    if not _load_settings().get("art_enabled", True):
        return _disabled_page("热门文章")
    store = _art_load()
    ent = store.get(src) or {}
    items = ent.get("items") or []
    name = _ART_NAMES[src]
    style = ('<style>.artitem{background:#fff;border:1px solid #dbe4f0;'
             'border-radius:10px;padding:12px 16px;margin:0 0 10px}'
             '.artttl{font-size:16.5px;font-weight:700;color:#173a5e;'
             'cursor:pointer}.artmeta{color:#7286a0;font-size:12.5px;'
             'margin:4px 0 5px}.artexc{color:#43536b;font-size:14px;'
             'line-height:1.65}</style>'
             '<script>function openArt(u){'
             'fetch("/openurl?u=" + encodeURIComponent(u))}</script>')
    head = ('<div style="color:#5a6b7f;font-size:13.5px;'
            'margin:0 0 10px">'
            f'数据来源：{name}热度前 20'
            + (f' · 抓取于 {ent["ts"]}' if ent.get("ts") else ' · 还没抓过')
            + f' <button onclick="goNav(\'/art/fetch?src={src}\')" '
              'style="font-size:13px;padding:4px 14px;border-radius:14px;'
              'border:1px solid #b9c8dc;background:#fff;color:#33507e;'
              'cursor:pointer;margin-left:8px">↻ 立即抓取</button></div>')
    if ent.get("err"):
        head += ('<div style="color:#b3402e;font-size:13.5px;'
                 'margin:0 0 10px">最近一次抓取失败：'
                 + _esc(ent["err"]) + '</div>')
    cards = ""
    for it in items:
        meta = " · ".join(x for x in [it.get("author") or "",
                                      it.get("time") or "",
                                      it.get("meta") or ""] if x)
        cards += (
            '<div class="artitem">'
            f'<a class="artttl" onclick="openArt(\'{it["url"]}\')">'
            + _esc(it.get("title") or "") + '</a>'
            f'<div class="artmeta">{_esc(meta)}</div>'
            '<div class="artexc">'
            + _esc(it.get("excerpt") or "") + '</div>'
            f'<button class="nannot" data-akey="art:{_esc(it["url"])}" '
            f'data-atitle="{_esc(it.get("title") or "")}">💬 评论</button>'
            '</div>')
    if not cards:
        cards = ('<div style="color:#7286a0;padding:26px 10px;'
                 'font-size:15px;line-height:1.9">暂时没有数据。'
                 '点上方「↻ 立即抓取」试一次'
                 + ('；雪球可在设置页粘 Cookie，或用「📌 同步雪球」书签一键同步。'
                    if src == "xq" else '。') + '</div>')
    inner = (style + _art_tabs(src) + head + cards
             + _annot_feed_assets())
    return _page("📰 热门文章", "", "雪球 / 淘股吧 / 韭研公社", inner)



XQ_SYNC_PATH = os.path.join(APP_DIR, "xq_sync.json")

XQ_BOOKMARKLET = (
    "javascript:(async()=>{try{let R=[];"
    "for(let p=1;p<=5;p++){"
    "let r=await fetch('https://stock.xueqiu.com/v5/stock/screener/quote/"
    "list.json?page='+p+'&size=100&order=desc&order_by=follow7d"
    "&market=CN&type=sh_sz',{credentials:'include'});"
    "let d=await r.json();let L=(d.data&&d.data.list)||[];"
    "for(let it of L)R.push(it);if(L.length<100)break}"
    "let t=null;try{t=await(await fetch('https://xueqiu.com/v4/statuses/"
    "public_timeline_by_category.json?since_id=-1&max_id=-1&count=30"
    "&category=-1',{credentials:'include'})).json()}catch(e){}"
    "await fetch('http://127.0.0.1:8765/xq/sync',{method:'POST',"
    "mode:'no-cors',headers:{'Content-Type':'text/plain'},"
    "body:JSON.stringify({rank:R,timeline:t})});"
    "alert('已同步到本地报告服务：热榜 '+R.length+' 名')"
    "}catch(e){alert('同步失败：'+e)}})()")


def _xq_sync_load():
    d = load_json(XQ_SYNC_PATH, {})
    return d if isinstance(d, dict) else {}


def _xq_sync_save(rank_items, timeline):
    """浏览器书签同步进来的雪球数据：热榜存同步档，热门存文章库。"""
    now = datetime.now(LOCAL_TZ)
    rows = []
    for it in rank_items or []:
        if not isinstance(it, dict):
            continue
        sym = it.get("symbol") or ""
        rows.append({"rk": len(rows) + 1, "code": sym[2:],
                     "mkt": sym[:2], "name": it.get("name") or "",
                     "price": it.get("current"),
                     "chg": it.get("percent"),
                     "f7": it.get("follow7d"),
                     "fall": it.get("follow")})
    save_json(XQ_SYNC_PATH,
              {"rank": {"ts": f"{now:%Y-%m-%d %H:%M}", "rows": rows}})
    n_art = 0
    if isinstance(timeline, dict):
        items = _xq_timeline_items(timeline)
        if items:
            store = _art_load()
            store["xq"] = {"ts": f"{now:%Y-%m-%d %H:%M}",
                           "items": items, "err": ""}
            save_json(ART_PATH, store)
            n_art = len(items)
    if rows or n_art:
        _tok_mark("xq", True)
    return len(rows), n_art


def _render_hot_xq(fresh=False):
    cache = _HOT_CACHE.setdefault("xq", {"ts": 0, "rows": None})
    if not (_load_settings().get("xq_token") or "").strip() \
            and not (_xq_sync_load().get("rank") or {}).get("rows"):
        inner = (
            _hot_tabs("xq")
            + '<div style="padding:26px 22px;color:#5a6b7f;'
              'font-size:15px;line-height:1.9">雪球关注榜需要登录状态。'
              '两个办法：<br>① 到 '
              '<a href="javascript:void(0)" '
              'onclick="goNav(\'/settings\')" '
              'style="color:#2563eb;font-weight:600">⚙ 设置页</a>'
              '「🔥 股票热榜」卡里粘贴雪球 Cookie；<br>'
              '② 用设置页里的「📌 同步雪球」书签：在雪球网页上点一下，'
              '数据直接同步过来（最稳，不用粘令牌）。</div>')
        return _page("🔥 股票热榜", "", "东财 / 雪球 / 同花顺", inner)
    sync = _xq_sync_load().get("rank") or {}
    if sync.get("rows"):
        rows, err = sync["rows"], ""
    else:
        try:
            if fresh or cache["rows"] is None \
                    or time.time() - cache["ts"] >= 60:
                cache.update(ts=time.time(), rows=_xq_hot())
            rows, err = cache["rows"], ""
        except Exception as ex:
            rows, err = [], f"雪球热榜取数失败：{ex}"
    now_s = time.strftime("%H:%M:%S", time.localtime())
    trs = []
    for r in rows:
        chg = r.get("chg")
        if isinstance(chg, (int, float)):
            cc = "#c0392b" if chg > 0 else "#1e8449" if chg < 0 else "#666"
            chg_s = (f'<span style="color:{cc};font-weight:700">'
                     f"{chg:+.2f}%</span>")
        else:
            chg_s = "—"
        price_s = (f"{r['price']:.2f}"
                   if isinstance(r.get("price"), (int, float)) else "—")
        medal = {1: "🥇", 2: "🥈", 3: "🥉"}.get(r["rk"], "")
        trs.append(
            f'<tr data-s="{r["code"]}{_esc(r.get("name") or "")}">'
            f'<td style="padding:7px 8px;text-align:center;'
            f'font-weight:700">{medal}{r["rk"]}</td>'
            f'<td style="padding:7px 8px">{r["code"]}</td>'
            f'<td style="padding:7px 8px"><a class="stk" '
            f'href="/jump?code={r["code"]}" '
            f'style="color:#1f3a5f;font-weight:600;text-decoration:none">'
            f'{_esc(r.get("name") or "—")}</a></td>'
            f'<td style="padding:7px 8px;text-align:right">{price_s}</td>'
            f'<td style="padding:7px 8px;text-align:right">{chg_s}</td>'
            f'<td style="padding:7px 8px;text-align:right;'
            f'font-weight:700;color:#b3540e">{_fmt_wan(r.get("f7"))}</td>'
            f'<td style="padding:7px 8px;text-align:right">'
            f'{_fmt_wan(r.get("fall"))}</td>'
            "</tr>")
    body_rows = "".join(trs) or (
        '<tr><td colspan="7" style="text-align:center;color:#888;'
        'padding:18px">暂无数据</td></tr>')
    sync_note = (f" · 浏览器同步于 {sync['ts']}"
                 if sync.get("rows") else "")
    inner = (
        _hot_tabs("xq")
        + '<div style="padding:14px 22px 4px;display:flex;gap:10px;'
          'align-items:center;flex-wrap:wrap">'
          '<span style="color:#5a6b7f;font-size:13.5px">数据来源：'
          '雪球关注榜（按 7 日新增关注排序，最多 500 名）· 更新 '
        + now_s + sync_note + '</span>'
          '<button onclick="goNav(\'/hot?src=xq&fresh=1\')" '
          'style="font-size:13.5px;padding:6px 14px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;background:#fff;'
          'cursor:pointer;color:#33506e">↻ 刷新数据</button>'
          '<input id="hotq" placeholder="搜代码/名称" '
          'oninput="hotFilter(this.value)" '
          'style="font-size:13.5px;padding:6px 12px;'
          'border:1.5px solid #c8d2dd;border-radius:18px;outline:none">'
          "</div>"
        + (f'<div style="padding:8px 22px;color:#c0392b">'
           f"{_esc(err)}</div>" if err else "")
        + '<div style="padding:10px 22px 20px;overflow-x:auto">'
          '<table style="width:100%;border-collapse:collapse;'
          'font-size:15px">'
          '<thead><tr style="background:#eef3f9;color:#33506e">'
          '<th style="padding:8px">排名</th>'
          '<th style="padding:8px;text-align:left">代码</th>'
          '<th style="padding:8px;text-align:left">名称</th>'
          '<th style="padding:8px;text-align:right">现价</th>'
          '<th style="padding:8px;text-align:right">涨跌幅</th>'
          '<th style="padding:8px;text-align:right">7日新增关注</th>'
          '<th style="padding:8px;text-align:right">总关注</th>'
          "</tr></thead>"
        + f"<tbody>{body_rows}</tbody></table>"
          '<div style="color:#8494a7;font-size:12.5px;padding-top:8px">'
          "关注数为雪球口径；点名称跳东财经典版。</div></div>"
        + "<script>function hotFilter(v){v=v.trim().toLowerCase();"
          "document.querySelectorAll('tbody tr').forEach(function(tr){"
          "var s=tr.getAttribute('data-s')||'';"
          "tr.style.display=(!v||s.toLowerCase().indexOf(v)>=0)"
          "?'':'none';});}</script>")
    return _page("🔥 股票热榜", "", "东财 / 雪球 / 同花顺", inner)


def render_top():
    amt, chg, src = _top_data()
    _st = _load_settings()
    top_auto = bool(_st.get("top_auto", False))
    top_sec = int(_st.get("top_interval_sec", 120) or 120)
    now_s = time.strftime("%H:%M:%S", time.localtime())

    def board(code):
        if code.startswith(("300", "301")):
            return "cyb"
        if code.startswith(("688", "689")):
            return "kcb"
        if code[:1] in "48" or code.startswith("920"):
            return "bj"
        return ""

    def yi(v):
        v = v or 0
        if v >= 1e12:
            return f"{v / 1e12:.2f}万亿"
        return f"{v / 1e8:.0f}亿"

    def amt_s(v):
        v = (v or 0) / 1e8
        return f"{v:.1f}亿" if v >= 100 else f"{v:.2f}亿"

    def pct(v, cls_on=True):
        v = v or 0
        cls = ""
        if cls_on:
            cls = ' class="up"' if v > 0 else (' class="dn"'
                                               if v < 0 else "")
        return f'<td{cls}>{"+" if v > 0 else ""}{v:.2f}%</td>'

    def tab_html(rows):
        out = ['<div style="overflow-x:auto"><table class="ztt">'
               '<tr><th>序</th><th>代码</th><th>名称</th><th>最新</th>'
               '<th>换手</th><th>振幅</th><th>总市值</th><th>成交额</th>'
               '<th>涨幅</th>'
               '<th>涨速</th><th>市盈率</th><th>流通市值</th>'
               '<th>量比</th></tr>']
        for i, r in enumerate(rows, 1):
            code = r.get("f12") or ""
            pe = r.get("f9")
            pe_s = f"{pe:.2f}" if isinstance(pe, (int, float)) \
                else "-"
            out.append(
                f'<tr data-b="{board(code)}"><td>{i}</td>'
                f'<td>{code}</td>'
                f'<td><a href="/jump?code={code}">'
                f'{_esc(r.get("f14") or "")}</a></td>'
                f'<td>{(r.get("f2") or 0):.2f}</td>'
                f'<td>{(r.get("f8") or 0):.2f}%</td>'
                f'<td>{(r.get("f7") or 0):.2f}%</td>'
                f'<td>{yi(r.get("f20"))}</td>'
                f'<td>{amt_s(r.get("f6"))}</td>'
                + pct(r.get("f3"))
                + pct(r.get("f22"))
                + f'<td>{pe_s}</td><td>{yi(r.get("f21"))}</td>'
                f'<td>{(r.get("f10") or 0):.2f}</td></tr>')
        out.append('</table></div>')
        return "".join(out)

    bar = (
        '<div class="ztbar"><span class="dt">全市场排行 TOP300</span>'
        f'<span class="cnt">数据来源：{src or "拉取失败"} · '
        f'{now_s} 更新</span>'
        '<button class="rfb" id="autobtn" onclick="tgAuto()">'
        f'自动刷新：{"开" if top_auto else "关"}</button>'
        '<button class="rfb" onclick="location.reload()">'
        '↻ 刷新</button></div>')
    filt = (
        '<div class="zfilt">过滤（勾选＝隐藏该板块）：'
        '<label><input type="checkbox" data-f="cyb" '
        'onchange="tgFilt()"> 创业板</label>'
        '<label><input type="checkbox" data-f="kcb" '
        'onchange="tgFilt()"> 科创板</label>'
        '<label><input type="checkbox" data-f="bj" '
        'onchange="tgFilt()"> 京A</label></div>')
    tabs = (
        '<div class="zttabs">'
        '<button class="ztab on" data-p="q1">成交额 TOP300</button>'
        '<button class="ztab" data-p="q2">涨幅 TOP300</button></div>')
    p1 = ('<div class="ztpane on" id="q1">' + tab_html(amt)
          + '</div>')
    p2 = ('<div class="ztpane" id="q2">' + tab_html(chg) + '</div>')
    js = ("<script>document.querySelectorAll('.ztab').forEach("
          "function(b){b.addEventListener('click',function(){"
          "document.querySelectorAll('.ztab').forEach(function(x){"
          "x.classList.remove('on')});b.classList.add('on');"
          "document.querySelectorAll('.ztpane').forEach(function(x){"
          "x.classList.remove('on')});"
          "document.getElementById(b.dataset.p).classList.add('on');"
          "})});"
          f"var _au={'true' if top_auto else 'false'};"
          f"var _sec={top_sec};"
          "function tgAuto(){"
          "fetch('/settings/set?top_auto='+(_au?'0':'1'))"
          ".then(function(){location.reload()})}"
          "if(_au){setInterval(function(){location.reload()},"
          "_sec*1000)}"
          "function tgFilt(){var off={};"
          "document.querySelectorAll('.zfilt input').forEach("
          "function(c){if(c.checked)off[c.dataset.f]=1});"
          "document.querySelectorAll('tr[data-b]').forEach("
          "function(tr){tr.style.display="
          "off[tr.dataset.b]?'none':''})}</script>")
    warn = ""
    if not amt:
        warn = ('<div style="background:#fef2f2;border:1px solid '
                '#f5c2c2;border-radius:10px;padding:10px 14px;'
                'margin-bottom:12px;color:#991b1b;font-size:14px">'
                '⚠ 本次没拉到数据（东财多条路径与新浪备源都没通），'
                '点「↻ 刷新」重试；若反复出现，把这行截图发我——'
                f'东财路径状态：{_esc(_EM_STATUS.get("clist", ""))}'
                '</div>')
    inner = (f"<style>{_ZT_CSS}{_TOP_CSS}</style>" + bar + warn + filt
             + tabs + p1 + p2 + js)
    return _page("全市场排行 TOP300", "", "", inner)
def render_kpl():
    d = _KPL_CACHE["data"] or _kpl_seed() or _kpl_data()
    f = _kpl_fragments(d)
    now = datetime.now(LOCAL_TZ)
    _st = _load_settings()
    _kpl_chk = " checked" if _st.get("kpl_auto", True) else ""
    _kpl_sec = int(_st.get("kpl_interval_sec", 300) or 300)
    _kpl_fast_chk = " checked" if _st.get("kpl_fast_on", True) else ""
    _kpl_fast_sec = int(_st.get("kpl_fast_sec", 10) or 10)
    _fopts = "".join(
        f'<option value="{_v}">{_lab}</option>'
        for _v, _lab in ((3, "3秒"), (5, "5秒"), (10, "10秒"),
                         (15, "15秒"), (20, "20秒"), (30, "30秒"),
                         (60, "1分钟")))
    _opts = "".join(
        f'<option value="{_v}">{_lab}</option>'
        for _v, _lab in ((15, "15秒"), (30, "30秒"), (45, "45秒"),
                         (60, "1分钟"), (90, "90秒"), (120, "2分钟"),
                         (180, "3分钟"), (240, "4分钟"), (300, "5分钟"),
                         (600, "10分钟"), (900, "15分钟"),
                         (1800, "30分钟")))
    dateline = f"{now:%Y-%m-%d} · 更新 {d['t']}"
    return f"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8">
<title>选股报告 · 开盘啦数据</title>
<style>{_PAGE_CSS}{_NAV_CSS}{_KPL_CSS}</style></head><body>
<div class="kplwrap">
  <div class="navtop"><div class="navttl">📊 开盘啦 · 实时数据</div>
  <span style="display:flex;gap:12px;align-items:center">
  <button class="kplrefresh" id="kplrefresh"
    onclick="kplRefresh()">↻ 刷新数据</button>
  <label class="kplsw"><input type="checkbox" id="kplauto"{_kpl_chk}
    onchange="kplAutoSet(this)"> 自动更新</label>
  <input class="kplsel" id="kplsec" list="kplsecs" value="{_kpl_sec}"
    style="width:62px" onchange="kplSecSet(this)">
  <datalist id="kplsecs">{_opts}</datalist>
  <span class="kplsw">秒</span>
  <label class="kplsw"><input type="checkbox" id="kplfast"{_kpl_fast_chk}
    onchange="kplFastSet(this)"> ⚡重点快刷</label>
  <input class="kplsel" id="kplfastsec" list="kplfastsecs"
    value="{_kpl_fast_sec}" style="width:52px"
    onchange="kplFastSecSet(this)">
  <datalist id="kplfastsecs">{_fopts}</datalist>
  <span class="kplsw">秒</span>
  <span class="navdate" id="kpldate">{dateline}</span>
  <button class="kplrefresh" onclick="toggleFS()">⛶ 全屏</button></span></div>
  {_secnav('kpl')}
  <div class="kplgrid2">
    <div class="lstack">
    <div class="kcard" id="moodcard">{f['mood']}</div>
    <div class="kcard" id="idxcard">
      <div class="khead"><span>📈 指数走势</span>
      <span class="pills"><span class="spill on"
        onclick="idxTab('sh', this)">上证</span><span class="spill"
        onclick="idxTab('cy', this)">创业板</span><span class="spill"
        onclick="idxTab('kc', this)">科创50</span><span class="spill"
        onclick="idxTab('kp', this)">韩国</span></span></div>
      <div id="idx-sh">{f['idx']}</div>
      <div id="idx-cy" style="display:none">{f['idxcy']}</div>
      <div id="idx-kc" style="display:none">{f['idxkc']}</div>
      <div id="idx-kp" style="display:none">{f['kospi']}</div>
    </div>
    </div>
    <div class="kcard">
      <div class="khead"><span>🔥 板块强度</span>
      <span class="pills"><span class="spill on" id="pill-pt"
        onclick="plateTab('top')">前五后五</span><span class="spill"
        id="pill-pa" onclick="plateTab('all')">全部</span></span></div>
      <div id="plate-top">{f['plate']}</div>
      <div id="plate-all" class="ztscroll" style="display:none">{f['plateall']}</div>
    </div>
    <div class="kcard">
      <div class="khead"><span>🔒 涨停 · 跌停（按封单排）</span>
      <span class="pills"><span class="spill on" id="pill-zt"
        onclick="ztTab('zt')">涨停</span><span class="spill" id="pill-dt"
        onclick="ztTab('dt')">跌停</span></span></div>
      <div id="ztwrap" class="ztscroll">{f['zt']}</div>
      <div id="dtwrap" class="ztscroll" style="display:none">{f['dt']}</div>
    </div>
  </div>
  <div class="kplgrid3">
    <div class="kcard">
      <div class="khead"><span>🌐 外围期货</span>
      <span class="kday">新浪财经 · 更新 {d['t']}</span></div>
      <div id="futureswrap">{f['ww']}</div>
    </div>
    <div class="kcard">
      <div class="khead"><span>📍 盘中异动标注</span>
      <span class="kday">{d['day']} · 上证分时</span></div>
      <div id="yidongwrap">{f['yidong']}</div>
    </div>
  </div>
  <div class="kplgrid3">
    <div class="kcard">
      <div class="khead"><span>📺 大盘直播</span>
      <span class="kday">{d['day']}</span></div>
      <div class="zbfeed" id="zbwrap">{f['zb']}</div>
    </div>
    <div class="kcard">
      <div class="khead"><span>🧾 复盘啦</span>
      <span class="fptabs"><span class="ftab on"
        onclick="fpTab('shuli', this)">盘面梳理</span><span class="ftab"
        onclick="fpTab('dongxiang', this)">市场动向</span><span class="ftab"
        onclick="fpTab('yuanyin', this)">涨停原因</span></span></div>
      <div class="fpane" id="pane-shuli">
        <div class="subpills"><span class="spill on" id="pill-ld"
          onclick="fpSub('ld')">盘面亮点</span><span class="spill"
          id="pill-hc" onclick="fpSub('hc')">大幅回撤</span></div>
        <div id="sub-ld">{f['ld']}</div>
        <div id="sub-hc" style="display:none">{f['hc']}</div>
      </div>
      <div class="fpane" id="pane-dongxiang" style="display:none">
        <div id="ttwrap">{f['tt']}</div>
      </div>
      <div class="fpane" id="pane-yuanyin" style="display:none">
        <div id="zywrap">{f['zy']}</div>
      </div>
    </div>
  </div>
  <p style="color:#93a7bf;font-size:13px;margin-top:14px">
  数据来自开盘啦公开接口（跌停名单为东方财富口径），每 5 分钟自动刷新；
  盘中为实时值，收盘后为当日收盘值。点股票名跳经典版。</p>
</div>
<div id="platemask" onclick="if(event.target===this)closePlate()">
  <div id="platepop">
    <div class="pp-head"><span id="pp-title">板块个股</span>
    <span class="pp-x" onclick="closePlate()">✕</span></div>
    <div id="pp-body"></div>
  </div>
</div>
<div id="moodmask" onclick="if(event.target===this)closeMood()">
  <div id="moodpop">
    <div class="pp-head"><span id="mp-title">名单</span>
    <span class="pp-x" onclick="closeMood()">✕</span></div>
    <div id="mp-body"></div>
    <div id="mp-pager"></div>
  </div>
</div>
<div class="toast" id="toast"></div>
<button class="grabbtn" id="grabbtn" data-tip="先复制文章链接，再点这里：抓取正文＋评论，存进报告列表"
  onclick="grabArticle()">🔗 抓文章</button>
<button class="fetchbtn" id="fetchbtn" data-tip="立即拉取最新报告邮件（最近 5 封）"
  onclick="manualFetch()">↻ 获取邮件</button>
<button class="quitbtn" onclick="goNav('/home')">🏠 主页</button>
<script>{_NAV_JS}</script>
<script>{_KPL_JS}</script>
</body></html>"""


def _page_bg(title, head_right, note, inner):
    """报告列表页专用：在 _page 外壳上加晨雾湖面背景图。"""
    html = _page(title, head_right, note, inner)
    css = ("<style>body{background:#232c38 url('/listbg.jpg') "
           "center/cover fixed no-repeat}"
           ".card{background:rgba(255,255,255,.93)}</style>")
    return html.replace("</head>", css + "</head>", 1)


def _list_entries(manifest):
    """报告列表只放邮箱报告＋抓取文章；星球帖只在星球投研页展示。"""
    return [e for e in manifest if e.get("src") != "zsxq"]


def _index_stamp():
    """报告列表（最新一天）的版本戳：日期＋份数＋最新一份的 id。
    最新一天有新报告到达或增删时变化，供列表页轮询比对、自动刷新
    （2026-11-09 用户点名：已打开的列表页看不到新邮件、要重开窗口）。"""
    with LOCK:
        manifest = load_manifest()
    entries = sorted(_list_entries(manifest),
                     key=lambda e: (e["date"], e["time"]), reverse=True)
    if not entries:
        return ""
    latest = entries[0]["date"]
    rows = [e for e in entries if e["date"] == latest]
    return f"v{VERSION}:{latest}:{len(rows)}:{rows[0].get('id', '')}"


def _autorefresh_html():
    return (
        "<script>(function(){"
        f"var STAMP={json.dumps(_index_stamp())};"
        "try{var y=sessionStorage.getItem('idxScroll');"
        "if(y){window.scrollTo(0,parseInt(y,10));"
        "sessionStorage.removeItem('idxScroll');}}catch(e){}"
        "setInterval(function(){"
        "if(document.hidden)return;"
        "fetch('/list-stamp',{cache:'no-store'})"
        ".then(function(r){return r.json();})"
        ".then(function(j){"
        "if(j&&j.stamp!==STAMP){"
        "try{sessionStorage.setItem('idxScroll',"
        "String(window.scrollY||0));}catch(e){}"
        "location.reload();}})"
        ".catch(function(){});"
        "},30000);"
        "setInterval(function(){fetch('/weather.json').then(function(r){return r.json()}).then(function(j){var el=document.getElementById('headright');if(el&&j.wx){el.textContent=el.textContent.replace(/ · 燕郊[^·]*$/, '')+' · '+j.wx;}}).catch(function(){});},600000);"
        "})();</script>")


def _mtime_key(*paths):
    out = []
    for p in paths:
        try:
            st = os.stat(p)
            out.append(f"{st.st_mtime_ns}:{st.st_size}")
        except OSError:
            out.append("-")
    return "|".join(out)


_PAGE_CACHE = {}


def render_index():
    """列表页渲染缓存：manifest/设置没变就回缓存页，不整页重拼
    （2026-11-09 性能版；键含当天日期，防跨日不刷新）。"""
    ck = (datetime.now().strftime("%Y-%m-%d-%H") + str(datetime.now().minute // 30) + "|"
          + _mtime_key(manifest_path(), SETTINGS_PATH,
                       discipline_push_state_path()))
    hit = _PAGE_CACHE.get("index")
    if hit and hit[0] == ck:
        return hit[1]
    html = _render_index_fresh()
    _PAGE_CACHE["index"] = (ck, html)
    return html


def _render_index_fresh():
    _articles_adstrip_once()
    with LOCK:
        manifest = load_manifest()
    entries = sorted(_list_entries(manifest),
                     key=lambda e: (e["date"], e["time"]), reverse=True)
    if not entries:
        return _page_bg("选股报告 · 本地", "",
                     "自动从邮箱下载、按日期存放；打开窗口时自动刷新"
                     "列表，有新报告会弹系统通知。",
                     _searchbar_html() +
                     '<p style="padding:4px 22px 18px">还没有报告，'
                     '第一封到达后会自动出现在这里。</p>').replace(
            "</body>", _autorefresh_html() + "</body>", 1)
    groups = _grouped(entries)
    latest = max(groups)
    parts = [_searchbar_html(),
             '<div class="layout">' + _sidebar_html(groups[latest])
             + '<div class="maincol">',
             _datebar(latest, len(groups[latest])),
             _rows_html(groups[latest])]
    older = [d for d in groups if d != latest]
    if not older:
        parts.append("</div></div>")
    if older:
        parts.append(
            f'<div class="foot" onclick="goNav(\'/history\')">'
            f'<span>🗂 历史报告（{len(older)} 天 · '
            f'{sum(len(groups[d]) for d in older)} 份）</span>'
            f'<span class="arrow">查看 →</span></div>')
    parts.append("</div></div>")
    return _page_bg("选股报告 · 本地",
                 f"{latest} · 最新一天 · 更新 {datetime.now():%H:%M}" + (f" · {_yanjiao_weather()}" if _yanjiao_weather() else ""),
                 "点行打开完整版；行尾按钮看正文，或在访达里定位源文件。",
                 "".join(parts)).replace(
        "</body>", _autorefresh_html() + "</body>", 1)


def render_history():
    with LOCK:
        manifest = load_manifest()
    entries = sorted(_list_entries(manifest),
                     key=lambda e: (e["date"], e["time"]), reverse=True)
    groups = _grouped(entries)
    parts = ['<div class="foot" onclick="goNav(\'/\')">'
             '<span>← 回到最新一天</span></div>']
    parts.insert(1, _searchbar_html())
    parts.append('<div class="layout">' + _sidebar_html(entries)
                 + '<div class="maincol">')
    for d in sorted(groups, reverse=True):
        parts.append(_datebar(d, len(groups[d])))
        parts.append(_rows_html(groups[d]))
    parts.append("</div></div>")
    return _page("选股报告 · 历史",
                 f"共 {len(groups)} 天 · {len(entries)} 份",
                 "全部历史报告，按日期排列。", "".join(parts))



# ---------------- 检索 ----------------

def _searchbar_html(q=""):
    return (f'<form class="searchbar" onsubmit="return doSearch(this)">'
            f'<input type="text" value="{_esc(q)}" '
            f'placeholder="搜索全部报告：股票名、代码、关键词…" '
            f'autocomplete="off">'
            f'<button type="submit">搜索</button></form>')


_TEXT_CACHE = {}
_TEXT_CACHE_LOCK = threading.Lock()
_TEXT_CACHE_BYTES = 0
_TEXT_CACHE_MAX_BYTES = 128 * 1024 * 1024
_TEXT_CACHE_MAX_ITEMS = 20000


def _plain_text(path):
    """报告文件转纯文本（搜索/摘要用）。按（mtime,size）缓存：文件没变
    直接回缓存，不再每次搜索都全盘重读＋正则清洗（2026-11-09 性能版）。"""
    global _TEXT_CACHE_BYTES
    try:
        st = os.stat(path)
        ck = (st.st_mtime_ns, st.st_size)
    except OSError:
        return ""
    with _TEXT_CACHE_LOCK:
        hit = _TEXT_CACHE.get(path)
        if hit and hit[0] == ck:
            return hit[1]
    try:
        with open(path, encoding="utf-8", errors="replace") as fh:
            raw = fh.read()
    except OSError:
        return ""
    raw = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", raw)
    raw = re.sub(r"(?s)<[^>]+>", " ", raw)
    raw = (raw.replace("&nbsp;", " ").replace("&amp;", "&")
              .replace("&lt;", "<").replace("&gt;", ">")
              .replace("&quot;", '"'))
    text = re.sub(r"\s+", " ", raw).strip()
    with _TEXT_CACHE_LOCK:
        nbytes = len(text.encode("utf-8", "replace"))
        old = _TEXT_CACHE.get(path)
        if old:
            _TEXT_CACHE_BYTES -= old[2]
        _TEXT_CACHE[path] = (ck, text, nbytes)
        _TEXT_CACHE_BYTES += nbytes
        # v93 性能：原逻辑是条数超 1500 就整表清空——语料一旦超过
        # 1500 个文件，缓存永远热不起来，每次搜索都全盘重读＋清洗
        # （实测 1700 文件语料每次搜索约 0.9s，旧版连搜三次不降）。
        # 改为按总字节预算（128MB，约可装下数千份报告的纯文本）＋
        # 条数上限管理，超限时从最旧开始淘汰到预算的 3/4。缓存内容
        # 与命中规则不变，搜索结果逐字相同，只是重复搜索不再冷扫。
        if _TEXT_CACHE_BYTES > _TEXT_CACHE_MAX_BYTES \
                or len(_TEXT_CACHE) > _TEXT_CACHE_MAX_ITEMS:
            _target = _TEXT_CACHE_MAX_BYTES * 3 // 4
            while len(_TEXT_CACHE) > 1 and (
                    _TEXT_CACHE_BYTES > _target
                    or len(_TEXT_CACHE) > _TEXT_CACHE_MAX_ITEMS):
                _k = next(iter(_TEXT_CACHE))
                _TEXT_CACHE_BYTES -= _TEXT_CACHE[_k][2]
                del _TEXT_CACHE[_k]
    return text


def _highlight(seg, q):
    out = []
    low, ql, pos = seg.lower(), q.lower(), 0
    while True:
        i = low.find(ql, pos)
        if i < 0:
            out.append(_esc(seg[pos:]))
            break
        out.append(_esc(seg[pos:i]))
        out.append(f'<span class="hl">{_esc(seg[i:i + len(q)])}</span>')
        pos = i + len(q)
    return "".join(out)


def _snippet(text, q, width=40):
    i = text.lower().find(q.lower())
    if i < 0:
        return ""
    start = max(0, i - width)
    end = min(len(text), i + len(q) + width)
    seg = _highlight(text[start:end], q)
    return ("…" if start > 0 else "") + seg + ("…" if end < len(text) else "")


def render_search(q):
    q = (q or "").strip()
    with LOCK:
        manifest = load_manifest()
    entries = sorted(manifest, key=lambda e: (e["date"], e["time"]),
                     reverse=True)
    results = []
    if q:
        root = reports_root()
        for e in entries:
            main = e.get("full") or e.get("body")
            if not main:
                continue
            snip = _snippet(_plain_text(os.path.join(root, main)), q)
            if not snip and q.lower() in e["subject"].lower():
                snip = "标题命中：" + _highlight(e["subject"], q)
            if snip:
                results.append((e, snip))
    bar = _searchbar_html(q)
    if not q:
        inner = (bar + '<p style="padding:6px 22px 18px">输入关键词后'
                 '点搜索：股票名、代码、任意词都行，搜标题＋正文全文。</p>')
    elif not results:
        inner = (bar + f'<p style="padding:6px 22px 18px">没找到'
                 f'「{_esc(q)}」，换个词试试（比如股票代码）。</p>')
    else:
        rows = []
        for i, (e, snip) in enumerate(results):
            cls = "srow alt" if i % 2 == 1 else "srow"
            rows.append(f'<div class="{cls}">' + _row_html(e)
                        + f'<div class="snipline">{snip}</div></div>')
        inner = (bar + f'<div class="note" style="padding-top:12px">'
                 f'「{_esc(q)}」共找到 {len(results)} 份 · 按日期倒序</div>'
                 + '<div class="rows">' + "".join(rows) + "</div>")
    return _page("选股报告 · 搜索",
                 f"共 {len(results)} 份" if q else "",
                 "搜全部报告（最新＋历史）的标题和正文。", inner)


# ---------------- 导航主页 ----------------

def _tiles_path():
    return os.path.join(reports_root(), "nav_tiles.json")


DEFAULT_TILES = [
    {"name": "东方财富", "url": "https://www.eastmoney.com",
     "color": "#c82828", "ch": "财"},
    {"name": "财联社", "url": "https://www.cls.cn",
     "color": "#d97706", "ch": "电"},
    {"name": "淘股吧", "url": "https://www.tgb.cn",
     "color": "#2563eb", "ch": "淘"},
    {"name": "知识星球", "url": "https://wx.zsxq.com",
     "color": "#0891b2", "ch": "星"},
    {"name": "开盘啦", "url": "https://www.kaipanla.com",
     "color": "#dc2626", "ch": "开"},
    {"name": "163邮箱", "url": "https://mail.163.com",
     "color": "#be1e2d", "ch": "邮"},
    {"name": "雪球", "url": "https://xueqiu.com",
     "color": "#0e74e9", "ch": "雪"},
    {"name": "韭研公社", "url": "https://www.jiuyangongshe.com",
     "color": "#16a34a", "ch": "韭"},
    {"name": "腾讯行情", "url": "https://gu.qq.com",
     "color": "#64748b", "ch": "讯"},
]
_TILE_COLORS = ["#2563eb", "#0891b2", "#16a34a", "#d97706",
                "#dc2626", "#7c3aed"]
_TILE_ICONS = {'东方财富': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAADcklEQVR4nL2XXYhVVRTHfzZL7aWiD1eZYaESpeJLIYof9WBRvRTjrqBeilIsHEQQcV70IYoJsgKLxoIKAtNa4gdCPU1IUkKRPmWkzSA12mzKolGqYWk9nH1jz/XcM/fKsfWy91nrv/f/f85Ze6+9oWaLQabFINNjkAfS8/VV+Ek1k88EHgVeA04A84E1wFE1Hygbc0WdAhJxl5pfAK4D1gHvAjtikEWXTUAMMikGeQnoBn5O7quAtcAoMADsiUGm1S4g/eOdQG9yHYpBbk1z3wwsBfYANwHbahMQg9wQg/QCx4HHkvsLNR8EFmbQpcBXqf94DJLHkA5JrwZWUCRaNzClCfJialdmvjuAk8BfwJXApjQWqFgFMciUNHgecDewiOLNWonereYhBpkODCYygH1q/kgMMgIo4MAtaj5CPlkM0kWRtfcAdwKzgK5WApvsOLAq9V/IyEmEAGOpFeBB4P1xAoAeYGubhLkNAw+p+W8xyH3AM03xU6nNV8C9DQF5Ej51CeTfAcvU/EQMcjuwqwRzJAa5EZia+eY3OrmAuR2S7wcWq/lQDDKHYq1fW4IbAO5q8s0sEzC5TeJR4Dk1f1jNf49BlgNfAjNKsAfV/CTFJ8/tv9+R58B5Jk66HcAGNT8dg0ymWFJbKsZtT213i/g4AT8Ct7XAHQA2q/kRgBhkCdBP9i9L7BjwcQyyDJjdjoChJgFngQ+BfjX/JhHPAfoYv9G0so1q7jFIT0lsuEzAIMUbfQLsBT5V8z8bwRjkCeA9Lt79yuwjNT8Qg8wDQkl8qEzARmB1KqXjLAaZTbFu20nUU8Dzqf8q5bvt4EUC1PxMxaQr2iQfA1aq+a8xyJPA/S1wXzc67VbDP9rEPavmh2OQGcCbFbhDnQr4vA3MejX/IBWxXcA1LXAjwNGOBKj5T8BnFZBeNX899fuBJRXYvWr+T0cCkr1R4rsArFHzPoAYZDXw9ATz7MwfOhGwn2z9AueAbjXfnsinUuwRVfYDcPCSBKi5A2+nx++BhWq+L4MsoLwY5fZW/vmhwyNZEjAL6FHz0abY+QnGjgLvNDtru5ik7D9NcR8os5fVfFOzs7aLiZqP0fpEdQ54pSxQ981oK/Btib9PzX+57ALU/G+K4pPvnMNUnDXr/gKo+TGKGtAQsT6vqv+bxSCLY5DdE+H+BeFcBIEPiY3nAAAAAElFTkSuQmCC', '财联社': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAABWUlEQVR4nKVTMUgCURj+7jgeImFHRIkKDjfddBCIm5ubCCFOEbg6JLjb1hIEQUtDQ1E4hRA2upTbudnieF14EC5pRRx2eQ1yvz7PQO2DB/e+/77vfe/nf4LBFBnAKYAClsMVgLJgMOVyBbGHB8FgijvLSvEYQgcFME0FADimBftRx+dNzefgM5APS5ArpbnH2U0dvXwRo/47ceL0D8FsmhM7pgW7qdM+kEpi8+KYdzWY4nrr+7nrevi4rhFvJTLuz9uAalYiQzW6AtNURFr3ZPyyvcNF/Qt0BXE9ROSw3VlI7OvBKpC8j9FgciLTVIhyiEshxWOQ4tFxwqdJQkowbHfgmBYJNk4qnGGkVUe4UUW4USUjYGYOgtk0tm7PqeiYFhyzi0AqSZzd1PGa3qM914OvegP9o7Op2FGfuJcvcj2YO8pMU7G2n1t4lP/1mEQAZYyf5rK4A7D7C/jGnxodwm+yAAAAAElFTkSuQmCC', '淘股吧': 'data:image/png;base64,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', '知识星球': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAAC+klEQVR4nL3Xz2tdRRQH8E8uIUgIQUq5dFECDaIgUqUbdSPBtlwQ0Y3WH9Uu7OIuXFhxIUVcdKHFlv4Bj1Ytgr/AH1nYykOhBUWluBJxIS6kFKmXUCSUUEIJLmZeMpnc17427/W7uvfMzPl+Z+bcc84dMyDKbmcaT2A3dmIWd8fh/3ABh5uq/m1QnzA+APE9OIwXcVefaVujuK14eCgCym5nEkdwaBChERO3Qt5XQNz113igz7pl/Ikmvm/BIt5s8fUI7sevbdcz1rJgF75FmQ0t4TQ+xy9NVS/3EZf6eh+vJKa3mqp+t6+AuPOfhbtMcUoIsIWbkSa+5nAuM6/gvqaq/+oZxpMFk/gyI1/C/qaq5wclTrCzxVZE+0YBQsCli5awt6nqn26DHNo+x5XcXrB69IeyyS9vglxT1efxQWZ+Oz3+VQHCd56exummqr+6XfJExEE8ioN4MA9AGCu7nSn8i8lou4YdTVVf3qyAQVDgyYQcPrtT5IRj353ZPh4lYdntPIUPhcT19Lj1kX8dP45SAN4TMucWnCiEqtbDxaaqr41YQBrsDxXWSipruX2UuJI8TxdCcuihcIdRCMHQQ16ARoGUY7GQ5GXMxJowGuaQc2YS09+F9bm5wGOjEhB9p9f8e4Hvskn7Rygg932uwFlcTYz7ym5n+7CZy25nBs8kpus4WzRVvYSPkoEJHB+2gOgz7Rnnm6pe6N3HUaEI9fB82e0cGBZz9LWvRVAIiKaqL+GdbMLJstvZMwTyPTiZmT9pqvrCqoCIY0gbkAmcKbudlzZBfgBnrD/6y3it95I3pduFpjQPwi/wRlPVFwcknsEJ64OO0M5XsVvaKCAunhU+zdlsaDkK+RTnm6q+mq2bwhxeEO47/+dYxnN5g7tBQHS2LRLNtY1HXLJWvEobTy3FAp5Nd35DAVFEITSqRzB1A+c3wzxebar6n7bBvgISISVeF/5wBi1WK/geR9t2fUsCEiHjeBx7sQv3YlroJxeFK/kDP+CbQQP2f2e21HWzJrCEAAAAAElFTkSuQmCC', '开盘啦': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAAFQUlEQVR4nL2XTWgVVxTHf3NnJjN5iT5LTBC/0cbUD9xkJUpBjUgKoihi0bS4kEoXQhEXAcF01YWCCzciLiylXbhQEb+QVAz6VFBs/YBEDSQ0TdWYNFFrkjd5797Txbw3b95LikpDDhy49z//c8+5c8+5HxATAwmTSHxj4JyBpwaGDATG87QBidT3pag/ERbaBLkxnho4lxs7wUSiYY2GP7Tvi4ZiLcX+H+cPDWvyfh2ADKwx0Ar4E0Y3uTIfaM3ABhdSKoCEwC8CvgBTpL7ALwEkHEkkmsSY+VF8njc+5lJscjjzUarJMSMjjeOI6fR441JscjiNjoFl41lTJsuUgRoDTKa6P/yAd+kS7pEj7+PWODpWl9NfvMCqrPzg8N9Mmxa1/eZm7Lo6AOz161HV1Zi6Oqy5cwsGts3o/v2Y3t48krAGPU9jWQpgRn//RwUwVF4etSuvXsX9/PP3B11fj2lvDzsixtFBoPIfM3fvYlVWYn/2GWr6dExfH7q7G5RCffIJdm1txMMYdDyhjAFg7No1dGcn/u7dmN5exi5eBNumfN++kBYEcTvFS5C49vm+BDdviojI8PHjEfZ6xw7JS19lpZTaBdevi4jIm7175fXOnWKMEWOMvP7yS+nz/ch2YPnyIjtHl/wiK9YWQOcwE8NNrO9v2oS7ciVqwQIAyhobydy7h+7owF68GLu+nvJcbgD4e/cSXLtG+vx5ABzxS3Zfz0NUblVsG/H9EHPdQgCeh2SzIX37diq++qrgYPNm/M2bo37lgQNFw1fs24c1cyajV6+GAWRz6+GtWoWzaBGW66KqqkL/ixbhbduG5bq49fWFGLdsQdJpMo8eMfb4MerXX/HXrcNSirGHDzFv3+KtXk1w40YYqFKUr1sHQHDnDsGjR+T90gXSBfL21Cn5WBlsaZEukOcNDSIiYoyRP5culdG2NhEReXf6tAx+/728O3MmsulZvFjyPrtAlM6ts/DxIoA1bx7Vp04BMNrWRrqjg8HDhzHpNGrePNyVK6nYujWc/YMHBF1d5H1qIErCfy5cINPbC47DjD17sGfOZCSVYrStDRyHsiVLmJYb6O/Dh2FsjJEbN8gOD6PfvMGePZt3Z8/ib9yI0Zqho0dJ37uHt2IFOA56YICR1lbUwoVkursLs+jwfYnrk2RSMi9fiojIq0OHIqy3qSn6jU+qqopsBo4c+eBl6zt4sMg2SsK8uLNmYdfUAJB+9oxsOh2WYSYTcXQQYGJ2JlcRHyImmyXuU8XXQwPJr7/GsixEhHe3b6MprntK+PH8eXv5Mi9bWsJlOnGCwR9/BOCv775j+NYtoLC35FUVnWK1tVTn6nY4lSLd04PJESfaiAxgJZNY+UPJtsFxCm3bDtuuC7m9xUomsZLJwqTue56+7/vyuK5ORjs7o3J69sUXct/35b7vy2/JpHTFcuD3qqroW9+xYx9dvn3HjoX2nqedbBBkgTIHUInwZO4/eZKhy5ejGVuAjuVANpYDRpdu5u8Xo3U+D7LWbRgCZgD4n37KnOZmur/9tijplO9TNmcOyYYGAAZ++gk9OgpA2ezZuNXVWJ6HBEEh6JJ+HMv09zP2/DnAaysFT4ElcWempDJKscniAM8cA+3xAKA44f4LmyROu2NVVFwRrbdE0NRdy7Fs+4p1PbwTdkj4YpmyJbCgB1iq1sKIgV0C6Sl8GaUN7FoLIwpgPaQENhjomewr+gTaI7BhPaQg9zgFaIBUKyxFqSaBRsIHSw2QEBFHILq8isi447sUExEjkAVGgFdAO0pdAX5uCDEA/gUZaDE5F6a7OAAAAABJRU5ErkJggg==', '163邮箱': 'data:image/png;base64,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', '雪球': 'data:image/png;base64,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', '韭研公社': 'data:image/png;base64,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', '腾讯行情': 'data:image/png;base64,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'}



_TILE_ORDER_PATH = os.path.join(APP_DIR, "home_tile_order.json")


def _load_tile_order():
    try:
        with open(_TILE_ORDER_PATH, encoding="utf-8") as fh:
            v = json.load(fh)
        return v if isinstance(v, list) else []
    except Exception:
        return []


def load_tiles():
    tiles = load_json(_tiles_path(), None)
    if not isinstance(tiles, list):
        return [dict(t) for t in DEFAULT_TILES]
    return [t for t in tiles if isinstance(t, dict) and t.get("url")]


def _tile_html(t, i):
    name = _esc(t.get("name", ""))
    url = _esc(t.get("url", ""))
    icon = t.get("icon") or _TILE_ICONS.get(t.get("name", ""), "")
    if icon:
        inner = f'<img src="{icon}" alt="">'
    else:
        ch = _esc(t.get("ch") or (t.get("name", "？")[:1]))
        inner = f'<span class="ch">{ch}</span>'
    return (f'<div class="tile" data-k="u:{url}" data-url="{url}" '
            f'onclick="tileClick(this, event)">'
            f'<span class="tilex" data-i="{i}" '
            f'onclick="tileDel(this, event)">✕</span>'
            f'<div class="tileicon">{inner}</div>'
            f'<div class="tilename">{name}</div></div>')


_NAV_CSS = """
body { background:#060a14 url('/wallpaper.jpg') center top/cover no-repeat;
       min-height:100vh; }
.navwrap { max-width:min(1550px,98vw); margin:0 auto 26px; }
.navtop { display:flex; align-items:baseline; padding:10px 6px 0; }
.navttl { color:#fff; font-size:25px; font-weight:bold;
  text-shadow:0 2px 12px rgba(0,0,0,.45); }
.navdate { margin-left:auto; color:rgba(230,240,252,.88); font-size:14px;
  text-shadow:0 1px 8px rgba(0,0,0,.5); }
.modes { display:flex; justify-content:center; margin:24px 0 14px; }
.modes .mode { border:1px solid rgba(255,255,255,.35); color:#e6eef8;
  background:rgba(10,22,44,.38); padding:7px 26px; font-size:15px;
  cursor:pointer; }
.modes .mode:first-child { border-radius:19px 0 0 19px; }
.modes .mode:last-child { border-radius:0 19px 19px 0; }
.modes .mode.on { background:rgba(255,255,255,.94); color:#1f3a5f;
  font-weight:bold; }
.navsearch { display:flex; }
.navsearch input { flex:1; min-width:0; font-size:17px; padding:14px 24px;
  border-radius:28px; border:1px solid rgba(255,255,255,.38);
  background:rgba(9,19,38,.46); color:#fff; outline:none;
  font-family:inherit; }
.navsearch input::placeholder { color:rgba(215,230,248,.78); }
.appcard { display:flex; align-items:center; gap:16px; margin-top:26px;
  background:rgba(11,23,45,.55); border:1px solid rgba(255,255,255,.22);
  border-radius:18px; padding:18px 22px; cursor:pointer; }
.appcard:hover { background:rgba(20,38,68,.62); }
.appicon { width:58px; height:58px; flex:none; border-radius:50%;
  background:rgba(255,255,255,.14); border:1px solid rgba(255,255,255,.3);
  font-size:27px; display:flex; align-items:center; justify-content:center; }
.appname { color:#fff; font-size:21px; font-weight:bold; }
.appsub { color:rgba(205,224,246,.88); font-size:13.5px; margin-top:3px; }
.apparrow { margin-left:auto; color:rgba(230,240,252,.9); font-size:32px;
  flex:none; }
.tilepanel { position:relative; margin-top:28px;
  background:rgba(9,17,33,.60);
  backdrop-filter:blur(10px); -webkit-backdrop-filter:blur(10px);
  border:1px solid rgba(255,255,255,.16); border-radius:18px;
  padding:20px 12px 12px; box-sizing:border-box; }
.grid { display:flex; flex-wrap:nowrap; gap:10px 4px;
  justify-content:center; }
.tile { flex:1 1 0; min-width:0; text-align:center; cursor:pointer;
  position:relative; padding:4px 0 2px; border-radius:14px; }
.tile:hover { background:rgba(255,255,255,.07); }
.tileicon { width:44px; height:44px; margin:0 auto; border-radius:50%;
  background:rgba(255,255,255,.13); border:1px solid rgba(255,255,255,.32);
  display:flex; align-items:center; justify-content:center;
  overflow:hidden; }
.tileicon img { width:33px; height:33px; border-radius:8px; }
.tileicon .ch { color:#fff; font-size:18px; font-weight:bold; }
.tileicon.add { color:#dbe7f5; font-size:20px; }
.tilename { color:#eef4fc; font-size:12px; margin-top:6px;
  text-shadow:0 1px 6px rgba(0,0,0,.55);
  overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.tilex { display:none; position:absolute; top:-2px; right:6px;
  width:22px; height:22px; line-height:22px; border-radius:50%;
  background:#dc2626; color:#fff; font-size:13px; font-weight:bold;
  z-index:2; }
.grid.editing .tilex { display:block; }
.editrow { position:absolute; top:5px; right:14px; margin:0;
  text-align:right; }
.editbtn { color:rgba(205,224,246,.8); font-size:12.5px; cursor:pointer;
  text-decoration:underline; }
.card.listcard { background:rgba(9,17,33,.60);
  border:1px solid rgba(255,255,255,.16);
  box-shadow:0 12px 32px rgba(0,0,0,.35); }
.listcard .datebar .d { color:#fff; }
.listcard .datebar .cnt { background:rgba(255,255,255,.16);
  color:#dbe7f5; }
.listcard .datebar .line { background:rgba(255,255,255,.18); }
.listcard .row.alt { background:rgba(255,255,255,.05); }
.listcard .row:hover { background:rgba(255,255,255,.10);
  border-left-color:#f5a623; }
.listcard .subj { color:#fff; }
.listcard .time { background:rgba(255,255,255,.16); color:#fff; }
.listcard .btn { background:rgba(255,255,255,.12); color:#eaf2fc;
  border-color:rgba(255,255,255,.28); box-shadow:none; }
.listcard .btn.tabopen { background:rgba(255,255,255,.92); color:#1f3a5f;
  border-color:transparent; }
.listcard .btn.src { background:rgba(255,255,255,.12); color:#f3d9ae;
  border-color:rgba(255,255,255,.28); }
.listcard .foot { background:rgba(255,255,255,.08); color:#dbe7f5; }
.listcard p { color:#c9d9ee; }
"""

_NAV_JS = r"""
var toastTimer = null;
function goNav(p) {
  var q = [];
  if (/[?&]panel=1/.test(location.search)) q.push('panel=1');
  if (/[?&]embed=1/.test(location.search)) q.push('embed=1');
  location.href = p + (q.length ? (p.indexOf('?') >= 0 ? '&' : '?') + q.join('&') : '');
}
function doSearch(f) {
  var v = f.querySelector('input').value.trim();
  if (!v) return false;
  goNav('/search?q=' + encodeURIComponent(v));
  return false;
}
function openReport(f) {
  if (/[?&]panel=1/.test(location.search)) {
    location.href = '/view?f=' + encodeURIComponent(f) + '&panel=1' +
      (/[?&]embed=1/.test(location.search) ? '&embed=1' : '');
    return;
  }
  if (location.hostname !== 'localhost' && location.hostname !== '127.0.0.1') {
    location.href = '/view?f=' + encodeURIComponent(f); return;
  }
  fetch('/popout?f=' + encodeURIComponent(f)).then(function(r) {
    if (!r.ok) location.href = '/view?f=' + encodeURIComponent(f);
  }).catch(function() {
    location.href = '/view?f=' + encodeURIComponent(f);
  });
}
function openInBrowser(f, el) {
  if (/[?&]embed=1/.test(location.search)) {
    var t = '';
    var row = (el && el.closest) ? el.closest('.row') : null;
    if (row) {
      var s = row.querySelector('.subj');
      if (s) t = s.textContent;
    }
    parent.postMessage({museTab: f, museTitle: t}, '*');
    return;
  }
  if (location.hostname !== 'localhost' && location.hostname !== '127.0.0.1') { location.href = '/view?f=' + encodeURIComponent(f); return; }
  fetch('/popout?f=' + encodeURIComponent(f));
}
if (/[?&]panel=1/.test(location.search)) {
  document.querySelectorAll('.newtab').forEach(function(el) {
    el.style.display = '';
  });
  document.querySelectorAll('.webbtn').forEach(function(el) {
    el.style.display = 'inline-block';
  });
}
function showToast(msg, ms) {
  var t = document.getElementById('toast');
  t.textContent = msg;
  t.style.display = 'block';
  clearTimeout(toastTimer);
  toastTimer = setTimeout(function() { t.style.display = 'none'; },
                           ms || 2600);
}
function grabArticle() {
  var old = document.getElementById('grabpanel');
  if (old) { old.remove(); return; }
  var d = document.createElement('div');
  d.id = 'grabpanel';
  d.style.cssText = 'position:fixed;right:22px;bottom:130px;z-index:70;background:#fff;border:1px solid #cbd5e1;border-radius:12px;padding:12px;box-shadow:0 8px 30px rgba(0,0,0,.25);width:min(86vw,340px)';
  d.innerHTML = '<div style="font-size:13px;color:#334155;margin-bottom:8px">粘贴文章链接（留空则用电脑剪贴板）</div>'
    + '<input id="graburl" type="url" inputmode="url" placeholder="https://…" style="width:100%;box-sizing:border-box;padding:10px;border:1px solid #cbd5e1;border-radius:8px;font-size:15px">'
    + '<div style="display:flex;gap:8px;margin-top:10px"><button id="grabgo" style="flex:1;padding:10px;border:0;border-radius:8px;background:#2563eb;color:#fff;font-size:15px">抓取</button>'
    + '<button id="grabcancel" style="padding:10px 14px;border:1px solid #cbd5e1;border-radius:8px;background:#fff;font-size:15px">取消</button></div>';
  document.body.appendChild(d);
  var inp = document.getElementById('graburl');
  inp.focus();
  document.getElementById('grabcancel').onclick = function(){ d.remove(); };
  document.getElementById('grabgo').onclick = function(){
    var u = inp.value.trim();
    var b = document.getElementById('grabbtn');
    d.remove();
    if (b) { b.disabled = true; b.textContent = '抓取中…'; }
    fetch('/grab' + (u ? ('?url=' + encodeURIComponent(u)) : '')).then(function(r){ return r.json(); })
      .then(function(j){
        if (b) { b.disabled = false; b.textContent = '🔗 抓文章'; }
        if (j.ok) { showToast('已抓取：《' + j.title + '》，正在打开…', 1800);
          setTimeout(function(){ goNav('/report'); }, 1000); }
        else { showToast(j.msg || '抓取失败', 4500); }
      }, function(){
        if (b) { b.disabled = false; b.textContent = '🔗 抓文章'; }
        showToast('抓取失败，稍后再试', 3000);
      });
  };
}
function delReport(qf, btn) {
  if (btn.dataset.arm) {
    fetch('/del?f=' + qf).then(function(r) { return r.json(); })
      .then(function(j) {
        if (j.ok) {
          showToast('已删除');
          setTimeout(function() { location.reload(); }, 500);
        } else { showToast('删除失败'); }
      }, function() { showToast('删除失败'); });
    return;
  }
  btn.dataset.arm = '1';
  var old = btn.textContent;
  btn.textContent = '确认删除？';
  btn.style.background = '#dc2626';
  btn.style.color = '#fff';
  btn.style.borderColor = '#dc2626';
  setTimeout(function() {
    btn.dataset.arm = '';
    btn.textContent = old;
    btn.style.background = '';
    btn.style.color = '';
    btn.style.borderColor = '';
  }, 2600);
}
function manualFetch() {
  var b = document.getElementById('fetchbtn');
  b.disabled = true;
  b.textContent = '获取中…';
  fetch('/fetch').then(function() { pollFetch(b); },
                       function() { pollFetch(b); });
}
function pollFetch(b) {
  fetch('/fetch-status').then(function(r) { return r.json(); })
    .then(function(s) {
      if (s.running) {
        setTimeout(function() { pollFetch(b); }, 2500);
        return;
      }
      b.disabled = false;
      b.textContent = '↻ 获取邮件';
      if (s.new > 0) {
        showToast('新到 ' + s.new + ' 份报告，正在刷新…', 1600);
        setTimeout(function() { location.reload(); }, 900);
      } else if (s.new === 0) {
        showToast('没有新邮件');
      } else {
        showToast('获取失败，稍后再试');
      }
    }, function() {
      setTimeout(function() { pollFetch(b); }, 3000);
    });
}
function quitService() {
  if (!confirm('退出报告服务？退出后就不再自动下载新报告了。')) return;
  var done = function() {
    showToast('服务已退出，这个页面可以关了', 5000);
  };
  fetch('/quit').then(done, done);
}
function reveal(f, name) {
  fetch('/reveal?f=' + encodeURIComponent(f)).then(function(r) {
    showToast(r.ok ? ('已在访达定位源文件：' + name)
                   : '定位失败，文件可能已被移动');
  });
}
var searchMode = 'report';
function setMode(m) {
  searchMode = m;
  document.querySelectorAll('.mode').forEach(function(b) {
    b.classList.toggle('on', b.dataset.m === m);
  });
  document.getElementById('navq').placeholder =
    (m === 'report') ? '搜报告：股票名、代码、任意关键词…'
                     : '搜全网…';
}
function navSearch(f) {
  var v = document.getElementById('navq').value.trim();
  if (!v) return false;
  if (searchMode === 'report') {
    goNav('/search?q=' + encodeURIComponent(v));
  } else {
    fetch('/openurl?u=' + encodeURIComponent(
      'https://www.bing.com/search?q=' + encodeURIComponent(v)));
  }
  return false;
}
function tileClick(el, ev) {
  if (document.getElementById('grid').classList.contains('editing'))
    return;
  var u = el.dataset.url;
  if (u) fetch('/openurl?u=' + encodeURIComponent(u));
}
function tileDel(el, ev) {
  ev.stopPropagation();
  if (!confirm('删掉这个快捷方式？')) return;
  fetch('/tiles/del?i=' + el.dataset.i).then(function() {
    location.reload();
  });
}
function tileAdd() {
  var name = prompt('快捷方式名称（比如：同花顺）');
  if (!name) return;
  var url = prompt('网址（比如：https://www.10jqka.com.cn）');
  if (!url) return;
  if (!/^https?:\/\//i.test(url)) url = 'https://' + url;
  fetch('/tiles/add?name=' + encodeURIComponent(name) +
        '&url=' + encodeURIComponent(url)).then(function() {
    location.reload();
  });
}
function toggleEdit() {
  var g = document.getElementById('grid');
  g.classList.toggle('editing');
  document.getElementById('editbtn').textContent =
    g.classList.contains('editing') ? '完成' : '编辑快捷方式';
  initDrag();
}
var _dragEl = null;
function initDrag() {
  var g = document.getElementById('grid');
  if (!g) return;
  var editing = g.classList.contains('editing');
  g.querySelectorAll('.tile').forEach(function(t) {
    t.ondragstart = t.ondragover = t.ondragend = null;
    if (!editing || !t.dataset.k || t.dataset.k === 'add') {
      t.removeAttribute('draggable');
      return;
    }
    t.draggable = true;
    t.ondragstart = function(e) {
      _dragEl = t;
      e.dataTransfer.effectAllowed = 'move';
      try { e.dataTransfer.setData('text/plain', t.dataset.k); }
      catch (x) {}
      t.style.opacity = '.45';
    };
    t.ondragover = function(e) {
      e.preventDefault();
      if (!_dragEl || _dragEl === t) return;
      var r = t.getBoundingClientRect();
      var after = (e.clientX - r.left) > r.width / 2;
      g.insertBefore(_dragEl, after ? t.nextSibling : t);
    };
    t.ondragend = function() {
      t.style.opacity = '';
      _dragEl = null;
      saveTileOrder();
    };
  });
}
function saveTileOrder() {
  var keys = [];
  document.querySelectorAll('#grid .tile').forEach(function(t) {
    if (t.dataset.k && t.dataset.k !== 'add') keys.push(t.dataset.k);
  });
  fetch('/tiles/order?keys=' + encodeURIComponent(keys.join(',')))
    .then(function() { showToast('快捷方式顺序已保存'); });
}
"""


# ---------------- 东财快讯页（财经要闻＋全球7×24） ----------------
_EM_UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
          "AppleWebKit/605.1.15 (KHTML, like Gecko) "
          "Version/17.0 Safari/605.1.15")
_NEWS_CACHE = {"t": 0.0, "hot": "", "fast": "", "ts": ""}


def _em_json(url, referer):
    req = urllib.request.Request(url, headers={
        "User-Agent": _EM_UA, "Referer": referer})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.loads(r.read().decode("utf-8", "replace"))


def _news_strip(summary, title):
    s = (summary or "").strip()
    t = (title or "").strip()
    if t and s.startswith("【" + t + "】"):
        s = s[len(t) + 2:].strip()
    return s


def _news_hot_html():
    url = ("https://np-listapi.eastmoney.com/comm/web/getNewsByColumns"
           "?client=web&biz=web_news_col&column=350&order=1"
           "&needInteractData=0&page_index=1&page_size=40"
           "&req_trace=" + str(int(time.time() * 1000)) +
           "&fields=code,showTime,title,mediaName,summary,url,uniqueUrl")
    d = _em_json(url, "https://news.eastmoney.com/")
    lst = ((d.get("data") or {}).get("list")) or []
    today = datetime.now().strftime("%Y-%m-%d")
    rows = []
    for it in lst:
        title = (it.get("title") or "").strip()
        if not title:
            continue
        st = (it.get("showTime") or "")
        hm = st[11:16] if len(st) >= 16 else ""
        if st and st[:10] != today:
            hm = st[5:10] + " " + hm
        summ = _news_strip(it.get("summary"), title)
        link = it.get("uniqueUrl") or it.get("url") or ""
        media = (it.get("mediaName") or "").strip()
        t_html = _esc(title)
        if link:
            t_html = ('<a class="nlink" href="#" onclick="openExt(\'' +
                      _esc(link.replace("'", '')) + '\');return false">' +
                      t_html + '</a>')
        akey = "news:" + (link or ("t:" + title + "|" + st))
        rows.append(
            '<div class="nrow"><div class="ntime">' + _esc(hm) +
            '</div><div class="nmain"><div class="ntitle">' + t_html +
            ('<span class="nsrc">' + _esc(media) + '</span>'
             if media else '') + '</div>' +
            ('<div class="nsum">' + _esc(summ) + '</div>'
             if summ else '') +
            '<button class="nannot" data-akey="' + _esc(akey) +
            '" data-atitle="' + _esc(title) + '">💬 评论</button>' +
            '</div></div>')
    return "".join(rows) or '<div class="nempty">暂时没拉到要闻</div>'


def _news_fast_html():
    url = ("https://np-listapi.eastmoney.com/comm/web/getFastNewsList"
           "?client=web&biz=web_724&fastColumn=102&sortEnd=&pageSize=50"
           "&req_trace=" + str(int(time.time() * 1000)))
    d = _em_json(url, "https://kuaixun.eastmoney.com/7_24.html")
    lst = ((d.get("data") or {}).get("fastNewsList")) or []
    rows = []
    for it in lst:
        title = (it.get("title") or "").strip()
        if not title:
            continue
        st = (it.get("showTime") or "")
        hm = st[11:16] if len(st) >= 16 else ""
        hot = " hot" if it.get("titleColor") else ""
        summ = _news_strip(it.get("summary"), title)
        chips = []
        for sitem in (it.get("stockList") or []):
            parts = str(sitem).split(".")
            if (len(parts) == 2 and len(parts[1]) == 6
                    and parts[1].isdigit()):
                code = parts[1]
                chips.append('<a class="nchip" href="#" onclick="jumpCode(\'' +
                             code + '\');return false">' + code + '</a>')
        rows.append(
            '<div class="nrow' + hot + '"><div class="ntime">' +
            _esc(hm) + '</div><div class="nmain">' +
            '<div class="ntitle">' + _esc(title) +
            ('<span class="nchips">' + "".join(chips) + '</span>'
             if chips else '') + '</div>' +
            ('<div class="nsum">' + _esc(summ) + '</div>'
             if summ else '') +
            '<button class="nannot" data-akey="news:t:' +
            _esc(title + "|" + st) + '" data-atitle="' + _esc(title) +
            '">💬 评论</button>' + '</div></div>')
    return "".join(rows) or '<div class="nempty">暂时没拉到快讯</div>'


def _news_data(fresh=False):
    now = time.time()
    if not fresh and _NEWS_CACHE["hot"] and now - _NEWS_CACHE["t"] < 10:
        return _NEWS_CACHE
    try:
        hot = _news_hot_html()
    except Exception:
        hot = _NEWS_CACHE.get("hot") or \
            '<div class="nempty">要闻拉取失败，稍后点刷新</div>'
    try:
        fast = _news_fast_html()
    except Exception:
        fast = _NEWS_CACHE.get("fast") or \
            '<div class="nempty">快讯拉取失败，稍后点刷新</div>'
    _NEWS_CACHE.update(t=now, hot=hot, fast=fast,
                       ts=datetime.now().strftime("%H:%M:%S"))
    return _NEWS_CACHE


_NEWS_CSS = """
body{background:#0d1526 url('/wallpaper.jpg') no-repeat center center fixed;
background-size:cover}
.kpltop{background:rgba(10,17,30,.86);color:#fff;position:sticky;top:0;
z-index:60;backdrop-filter:blur(10px);-webkit-backdrop-filter:blur(10px);
border-bottom:1px solid rgba(255,255,255,.16);
box-shadow:0 4px 18px rgba(0,0,0,.35)}
.kpltop .navdate{color:#cfe0f2}
.autowrap{color:#e8eefc}
.secin{background:rgba(255,255,255,.14);color:#fff;
border:1px solid rgba(255,255,255,.4);border-radius:6px}
.backbtn{background:rgba(255,255,255,.14);border:1px solid rgba(255,255,255,.45);
color:#fff}
.backbtn:hover{background:rgba(255,255,255,.28)}
.newswrap{max-width:1240px;margin:16px auto 36px;padding:0 16px}
.ntabs{display:flex;gap:10px;margin:14px 0}
.ntab{padding:9px 24px;border-radius:999px;background:rgba(255,255,255,.14);
color:#e8eefc;font-size:15px;font-weight:700;cursor:pointer;
border:1px solid rgba(255,255,255,.3);backdrop-filter:blur(8px);
-webkit-backdrop-filter:blur(8px)}
.ntab.on{background:#2f6fb3;color:#fff;border-color:#2f6fb3}
.nfeed{background:rgba(255,255,255,.95);border:1px solid rgba(255,255,255,.55);
border-radius:14px;padding:6px 20px;backdrop-filter:blur(12px);
-webkit-backdrop-filter:blur(12px);box-shadow:0 12px 36px rgba(0,0,0,.4)}
.nrow{display:flex;gap:14px;padding:11px 2px;border-bottom:1px solid #e7ecf3}
.nrow:last-child{border-bottom:none}
.ntime{flex:none;width:88px;color:#8a97a8;font-size:13px;padding-top:3px;
font-variant-numeric:tabular-nums}
.nmain{flex:1;min-width:0}
.ntitle{font-size:15.5px;font-weight:600;color:#1c2b3a;line-height:1.5}
.nrow.hot .ntitle{color:#c0392b}
.nlink{color:inherit;text-decoration:none}
.nlink:hover{text-decoration:underline}
.nsrc{margin-left:8px;font-size:12px;color:#93a2b5;font-weight:400}
.nsum{color:#5a6a7d;font-size:13.5px;line-height:1.65;margin-top:3px;
display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;
overflow:hidden}
.nchips{margin-left:6px}
.nchip{display:inline-block;background:#eef3fa;color:#20518f;border-radius:6px;
padding:0 6px;font-size:12px;margin-right:4px;text-decoration:none}
.nempty{padding:22px;color:#8a97a8;text-align:center}

.kpltop{flex-wrap:nowrap;padding:8px 12px;gap:8px;font-size:15px}
.kpltop .kplrefresh{padding:6px 11px;font-size:13.5px;white-space:nowrap}
.kpltop .autowrap{white-space:nowrap;font-size:13.5px}
.kpltop .secin{width:56px;padding:4px 6px}
.kpltop .navdate{font-size:12.5px;white-space:nowrap;color:#9db4d0}

.newsbar{display:flex;justify-content:space-between;align-items:center;
flex-wrap:wrap;gap:10px 14px;background:rgba(10,17,30,.86);
backdrop-filter:blur(10px);-webkit-backdrop-filter:blur(10px);
border-bottom:1px solid rgba(255,255,255,.16);position:sticky;top:0;
z-index:60;padding:10px 18px;box-shadow:0 4px 18px rgba(0,0,0,.35)}
.nbgroup{display:flex;align-items:center;gap:12px;flex-wrap:nowrap}
.nbtitle{color:#fff;font-size:19px;font-weight:bold;white-space:nowrap}
.newsbar .navdate{margin-left:2px;color:#9db4d0;font-size:12.5px;
white-space:nowrap}
.newswrap{max-width:1600px}
"""


_NEWS_JS = """
function newsBack() {
  if (history.length > 1) { history.back(); }
  else { goNav('/home'); }
}
function newsTab(w) {
  document.getElementById('pane-hot').style.display =
    w === 'hot' ? '' : 'none';
  document.getElementById('pane-fast').style.display =
    w === 'fast' ? '' : 'none';
  document.getElementById('tab-hot').className =
    'ntab' + (w === 'hot' ? ' on' : '');
  document.getElementById('tab-fast').className =
    'ntab' + (w === 'fast' ? ' on' : '');
}
function openExt(u) { fetch('/openurl?u=' + encodeURIComponent(u)); }
function emQuoteUrl(c) { c = String(c);
  var p = c.indexOf('920') === 0 ? 'bj' : /^[69]/.test(c) ? 'sh'
        : /^[48]/.test(c) ? 'bj' : 'sz';
  return 'https://quote.eastmoney.com/' + p + c + '.html'; }
function jumpCode(c) {
  if (/Android|iPhone|iPad|iPod/i.test(navigator.userAgent)) {
    location.href = emQuoteUrl(c); return; }
  fetch('/jump?code=' + c); }
var fsTriedN = false;
function toggleFS() {
  if (document.fullscreenElement) { document.exitFullscreen(); return; }
  function fb() { if (!fsTriedN) { fsTriedN = true; fetch('/fs'); } }
  try {
    var r = document.documentElement.requestFullscreen();
    if (r && r.catch) { r.catch(fb); }
    setTimeout(function() {
      if (!document.fullscreenElement) fb();
    }, 700);
  } catch (e) { fb(); }
}
var newsTimer = null;
function newsSecVal() {
  var el = document.getElementById('newssec');
  var v = parseInt(String(el.value).replace(/[^0-9]/g, ''), 10);
  if (!v) v = 120;
  if (v < 30) v = 30;
  if (v > 1800) v = 1800;
  el.value = v;
  return v;
}
function newsStartTimer() {
  newsStopTimer();
  if (!document.getElementById('newsauto').checked) return;
  newsTimer = setInterval(function() { newsRefresh(false); },
    newsSecVal() * 1000);
}
function newsStopTimer() {
  if (newsTimer) { clearInterval(newsTimer); newsTimer = null; }
}
function newsAutoChange() {
  var on = document.getElementById('newsauto').checked;
  fetch('/settings/set?news_auto=' + (on ? '1' : '0'));
  newsStartTimer();
  showToast(on ? '快讯自动更新已开' : '快讯自动更新已关');
}
function newsSecChange() {
  var v = newsSecVal();
  fetch('/settings/set?news_sec=' + v);
  newsStartTimer();
}
function newsRefresh(manual) {
  fetch('/news.json' + (manual ? '?fresh=1' : '')).then(function(r) {
    return r.json();
  }).then(function(d) {
    if (d.hot) document.getElementById('pane-hot').innerHTML = d.hot;
    if (d.fast) document.getElementById('pane-fast').innerHTML = d.fast;
    if (d.ts) document.getElementById('newsdate').textContent =
      '更新 ' + d.ts;
    if (manual) showToast('已刷新');
  }).catch(function() {});
}
newsStartTimer();
"""


def render_news():
    s = _load_settings()
    d = _news_data()
    nauto = " checked" if s.get("news_auto", True) else ""
    nsec = int(s.get("news_interval_sec", 120) or 120)
    dateline = "更新 " + (d["ts"] or datetime.now().strftime("%H:%M:%S"))
    secopts = "".join(
        '<option value="%d">%s</option>' % (v, lab) for v, lab in
        [(15, "15 秒"), (30, "30 秒"), (45, "45 秒"), (60, "1 分钟"),
         (90, "90 秒"), (120, "2 分钟"), (180, "3 分钟"), (240, "4 分钟"),
         (300, "5 分钟"), (600, "10 分钟"), (900, "15 分钟"),
         (1800, "30 分钟")])
    return f"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8">
<title>东财快讯</title><style>{_PAGE_CSS}{_NAV_CSS}{_KPL_CSS}{_NEWS_CSS}</style></head>
<body>
<div class="newsbar"><span class="nbgroup">
  <button class="kplrefresh backbtn" onclick="newsBack()">← 返回</button>
  <span class="nbtitle">📰 东方财富 · 新闻</span>
  <span class="navdate" id="newsdate">{dateline}</span></span>
<span class="nbgroup">
  <button class="kplrefresh" onclick="newsRefresh(true)">↻ 刷新数据</button>
  <label class="kplsw"><input type="checkbox" id="newsauto"{nauto}
    onchange="newsAutoChange()"> 自动更新</label>
  <input class="kplsel" id="newssec" list="newssecs" value="{nsec}"
    style="width:62px" onchange="newsSecChange()">
  <datalist id="newssecs">{secopts}</datalist>
  <span class="kplsw">秒</span>
  <button class="kplrefresh" onclick="toggleFS()">⛶ 全屏</button></span></div>
<div class="newswrap">
  <div class="ntabs">
    <span class="ntab on" id="tab-hot" onclick="newsTab('hot')">🔥 财经要闻</span>
    <span class="ntab" id="tab-fast" onclick="newsTab('fast')">⚡ 全球7×24</span>
  </div>
  <div class="nfeed" id="pane-hot">{d['hot']}</div>
  <div class="nfeed" id="pane-fast" style="display:none">{d['fast']}</div>
</div>
<div class="toast" id="toast"></div>
<button class="grabbtn" id="grabbtn" data-tip="先复制文章链接，再点这里：抓取正文＋评论，存进报告列表"
  onclick="grabArticle()">🔗 抓文章</button>
<button class="fetchbtn" id="fetchbtn" data-tip="立即拉取最新报告邮件（最近 5 封）"
  onclick="manualFetch()">↻ 获取邮件</button>
<button class="quitbtn" onclick="goNav('/home')">🏠 主页</button>
<script>{_NAV_JS}</script>
<script>{_NEWS_JS}</script>
</body></html>"""



def render_settings():
    s = _load_settings()
    mail_min = int(s.get("mail_interval_sec", 300) or 300) // 60
    kpl_sec = int(s.get("kpl_interval_sec", 300) or 300)

    def opts(choices):
        return "".join(f'<option value="{v}">{lab}</option>'
                       for v, lab in choices)

    mail_opts = opts([(1, "1 分钟"), (2, "2 分钟"), (3, "3 分钟"),
                      (5, "5 分钟"), (10, "10 分钟"), (15, "15 分钟"),
                      (20, "20 分钟"), (30, "30 分钟"), (45, "45 分钟"),
                      (60, "60 分钟")])
    kpl_opts = opts([(15, "15 秒"), (30, "30 秒"), (45, "45 秒"),
                     (60, "1 分钟"), (90, "90 秒"), (120, "2 分钟"),
                     (180, "3 分钟"), (240, "4 分钟"), (300, "5 分钟"),
                     (600, "10 分钟"), (900, "15 分钟"),
                     (1800, "30 分钟")])
    mail_chk = " checked" if s.get("mail_auto", True) else ""
    kpl_chk = " checked" if s.get("kpl_auto", True) else ""
    kpl_fast_chk = " checked" if s.get("kpl_fast_on", True) else ""
    kpl_fast_sec = int(s.get("kpl_fast_sec", 10) or 10)
    kpl_fast_opts = opts([(3, "3 秒"), (5, "5 秒"), (10, "10 秒"),
                          (15, "15 秒"), (20, "20 秒"), (30, "30 秒"),
                          (60, "1 分钟")])
    news_sec = int(s.get("news_interval_sec", 120) or 120)
    news_chk = " checked" if s.get("news_auto", True) else ""
    kpl_en_chk = " checked" if s.get("kpl_enabled", True) else ""
    news_en_chk = " checked" if s.get("news_enabled", True) else ""
    zt_en_chk = " checked" if s.get("zt_enabled", True) else ""
    zt_chk = " checked" if s.get("zt_auto", False) else ""
    zt_sec = int(s.get("zt_interval_sec", 300) or 300)
    top_en_chk = " checked" if s.get("top_enabled", True) else ""
    hot_en_chk = " checked" if s.get("hot_enabled", True) else ""
    top_chk = " checked" if s.get("top_auto", False) else ""
    top_sec = int(s.get("top_interval_sec", 120) or 120)
    zsxq_en_chk = " checked" if s.get("zsxq_enabled", True) else ""
    zsxq_min = int(s.get("zsxq_interval_min", 30) or 30)
    zsxq_opts = opts([(10, "10 分钟"), (20, "20 分钟"), (30, "30 分钟"),
                      (60, "1 小时"), (120, "2 小时")])
    art_en_chk = " checked" if s.get("art_enabled", True) else ""
    _web_pw = (CFG or {}).get("web_password") or ""
    pw_on_chk = " checked" if _web_pw else ""
    pw_off_chk = "" if _web_pw else " checked"
    natok_status = "已设置" if (CFG or {}).get("natapp_token") else "未设置"
    _mod_chk = {k: (" checked" if s.get(k, True) else "")
                for k in ("tunnel_enabled_mod", "nodes_enabled",
                          "health_enabled", "browser_enabled", "m1_enabled",
                          "update_enabled")}
    _tgbtok = (s.get("tgb_token") or "").strip()
    tgb_tok_status = (f"已保存（尾号 …{_tgbtok[-4:]}）" if _tgbtok
                      else "还没保存")
    _jytok = (s.get("jy_token") or "").strip()
    jy_tok_status = (f"已保存（尾号 …{_jytok[-4:]}）" if _jytok
                     else "还没保存")
    art_min = int(s.get("art_interval_min", 30))
    art_opts = opts([(10, "10 分钟"), (20, "20 分钟"), (30, "30 分钟"),
                     (60, "1 小时"), (120, "2 小时")])
    art_state_lines = "；".join([
        _tok_status_line("xq", "雪球"), _tok_status_line("tgb", "淘股吧"),
        _tok_status_line("jy", "韭研公社")])
    xq_bm = _esc(XQ_BOOKMARKLET)
    _xqtok = (s.get("xq_token") or "").strip()
    xq_tok_status = (f"已保存（尾号 …{_xqtok[-4:]}）" if _xqtok
                     else "还没保存令牌（雪球页签需要）")
    _ztok = (s.get("zsxq_token") or "").strip()
    zsxq_tok_status = (f"已保存（尾号 …{_ztok[-4:]}）" if _ztok
                       else "还没保存令牌")
    _zst = _zsxq_state()
    zsxq_status = "；".join(
        f"{n}：最近 {(_zst.get(g) or {}).get('last_fetch') or '—'}"
        f"，新增 {(_zst.get(g) or {}).get('last_new', 0)} 条"
        + (f"，⚠️ {(_zst.get(g) or {}).get('last_error')}"
           if (_zst.get(g) or {}).get("last_error") else "")
        for g, n in ZSXQ_GROUPS)
    card = ("background:#fff;border:1px solid #dbe2ec;border-radius:14px;"
            "padding:16px 18px;margin:14px 0")
    ttl = "font-size:16px;font-weight:800;margin-bottom:6px"
    row = ("display:flex;align-items:center;gap:14px;flex-wrap:wrap;"
           "margin-top:10px;font-size:14px")
    sel = ("padding:6px 10px;border:1px solid #c9d4e4;border-radius:8px;"
           "font-size:14px;background:#fff")
    tip = "color:#7286a0;font-size:12.5px;margin-top:8px;line-height:1.6"
    inner = f"""
<div style="{card}">
  <div style="{ttl}">📬 邮件自动拉取</div>
  <div style="{row}">
    <label><input type="checkbox"{mail_chk}
      onchange="setOpt('mail_auto=' + (this.checked ? '1' : '0'),
        this.checked ? '邮件自动拉取已开' : '邮件自动拉取已关')"> 自动拉取</label>
    <span>间隔（分钟，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="mailmins" value="{mail_min}"
        onchange="setMin(this, 'mail_min', 1, 120, '邮件拉取间隔', ' 分钟')">
      <datalist id="mailmins">{mail_opts}</datalist>
    </span>
  </div>
  <div style="{tip}">关掉后不再自动查邮件；右下角「↻ 获取邮件」手动拉仍然可用。
  工作日 9:27–9:45 竞价时段仍会加密到 30 秒一次（之前定的竞价加密）；周六、周日自动放缓到 30 分钟一次，自动拉取每趟最多取最近 5 封新邮件。</div>
</div>
<div style="{card}">
  <div style="{ttl}">📊 开盘啦数据自动刷新</div>
  <div style="{row}">
    <label><input type="checkbox"{kpl_en_chk}
      onchange="setOpt('kpl_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '开盘啦模块已启用' : '开盘啦模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后所有入口隐藏、页面停用（不只是停刷新）</span>
  </div>
  <div style="{row}">
    <label><input type="checkbox"{kpl_chk}
      onchange="setOpt('kpl_auto=' + (this.checked ? '1' : '0'),
        this.checked ? '开盘啦自动刷新已开' : '开盘啦自动刷新已关')"> 自动刷新</label>
    <span>间隔（秒，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="kplsecs2" value="{kpl_sec}"
        onchange="setMin(this, 'kpl_sec', 15, 1800, '开盘啦刷新间隔', ' 秒')">
      <datalist id="kplsecs2">{kpl_opts}</datalist>
    </span>
  </div>
  <div style="{row}">
    <label><input type="checkbox"{kpl_fast_chk}
      onchange="setOpt('kpl_fast=' + (this.checked ? '1' : '0'),
        this.checked ? '重点快刷已开' : '重点快刷已关')"> ⚡重点快刷</label>
    <span>只刷市场人气＋指数走势，间隔（秒）
      <input style="{sel}width:110px" list="kplfastsecs2" value="{kpl_fast_sec}"
        onchange="setMin(this, 'kpl_fast_sec', 3, 300, '重点快刷间隔', ' 秒')">
      <datalist id="kplfastsecs2">{kpl_fast_opts}</datalist>
    </span>
  </div>
  <div style="{tip}">关掉后开盘啦页面不再自动更新；页面右上角「↻ 刷新数据」仍可手动刷。
  开盘啦页面顶栏也有同样的开关和频率，改哪边都一样。自动刷新与重点快刷都只在交易时段（工作日 9:15–11:35、12:55–15:05）跑，非交易时间数据已定格、自动停，只留最后一份。</div>
</div>
<div style="{card}">
  <div style="{ttl}">📰 东财快讯自动刷新</div>
  <div style="{row}">
    <label><input type="checkbox"{news_en_chk}
      onchange="setOpt('news_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '快讯模块已启用' : '快讯模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后所有入口隐藏、页面停用（不只是停刷新）</span>
  </div>
  <div style="{row}">
    <label><input type="checkbox"{news_chk}
      onchange="setOpt('news_auto=' + (this.checked ? '1' : '0'),
        this.checked ? '快讯自动刷新已开' : '快讯自动刷新已关')"> 自动刷新</label>
    <span>间隔（秒，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="kplsecs2" value="{news_sec}"
        onchange="setMin(this, 'news_sec', 30, 1800, '快讯刷新间隔', ' 秒')">
    </span>
  </div>
  <div style="{tip}">财经要闻＋全球7×24 快讯页的自动刷新；关掉后页面不再自动更新，
  顶栏「↻ 刷新数据」仍可手动刷。快讯页顶栏也有同样的开关和频率。</div>
</div>
<div style="{card}">
  <div style="{ttl}">🔥 股票热榜</div>
  <div style="{row}">
    <label><input type="checkbox"{hot_en_chk}
      onchange="setOpt('hot_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '热度排行模块已启用' : '热度排行模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后所有入口隐藏、页面停用（不只是停刷新）</span>
  </div>
  <div style="{row}">
    <span>雪球令牌（只存本机）：{xq_tok_status}
      <input type="password" id="xqtoken" style="{sel}width:280px"
        placeholder="粘贴 xq_a_token" autocomplete="off">
      <button onclick="saveXqToken()"
        style="font-size:14px;padding:7px 16px;border:none;border-radius:18px;background:#1f3a5f;color:#fff;font-weight:bold;cursor:pointer">保存令牌</button>
    </span>
  </div>
  <div style="{row}">
    <span>浏览器同步（最稳，不用令牌）：在 Chrome 里打开本页，把这个按钮拖到书签栏
      <a href="{xq_bm}" onclick="alert('别点我：把我拖到书签栏，然后在雪球网页上点我');return false"
        style="display:inline-block;background:#b45309;color:#fff;padding:7px 16px;border-radius:18px;font-weight:bold;text-decoration:none;font-size:14px">📌 同步雪球</a>
      之后打开雪球任意页面点一下它，热榜＋热门文章就同步到本地（用你浏览器自己的登录状态抓，绕开接口拦截）。
    </span>
  </div>
  <div style="{tip}">东方财富股吧人气榜（官方榜单共 100 名），点开页面现拉、60 秒内缓存；顶栏有刷新按钮。
  雪球关注榜匿名访问会被雪球拒绝，需要令牌：电脑浏览器打开 xueqiu.com 并登录 → F12 → 「应用/Application」→ 左侧 Cookie → 点 xueqiu.com → 找到 xq_a_token 一行，复制它的值粘到上面保存；整串 Cookie 也收（F12→网络→点 xueqiu.com 请求→标头里的 Cookie 整行），效果更好。令牌只存本机；失效后雪球页签会报错，重新取一次即可。</div>
</div>
<script>
function saveXqToken() {{
  var v = document.getElementById('xqtoken').value.trim();
  if (!v) {{ alert('先粘贴令牌再保存'); return; }}
  setOpt('xq_token=' + encodeURIComponent(v), '雪球令牌已保存');
}}
</script>
<div style="{card}">
  <div style="{ttl}">🪐 知识星球（本地抓取）</div>
  <div style="{row}">
    <label><input type="checkbox"{zsxq_en_chk}
      onchange="setOpt('zsxq_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '星球模块已启用' : '星球模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后星球投研入口隐藏、不再抓取（已存的帖子还在）</span>
  </div>
  <div style="{row}">
    <span>登录令牌（只存本机）：{zsxq_tok_status}
      <input type="password" id="zsxqtok" style="{sel}width:280px"
        placeholder="粘贴 zsxq_access_token" autocomplete="off">
      <button onclick="saveZsxqToken()"
        style="font-size:14px;padding:7px 16px;border:none;border-radius:18px;background:#1f3a5f;color:#fff;font-weight:bold;cursor:pointer">保存令牌</button>
    </span>
    <span>自动拉取间隔（分钟，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="zsxqmins" value="{zsxq_min}"
        onchange="setMin(this, 'zsxq_min', 5, 240, '星球拉取间隔', ' 分钟')">
      <datalist id="zsxqmins">{zsxq_opts}</datalist>
    </span>
  </div>
  <div style="{tip}">取令牌：电脑浏览器打开 wx.zsxq.com 并登录 → 按 F12 打开控制台 → 输入
  copy(localStorage.getItem('zsxq_access_token')) 回车（令牌就复制好了）→ 回来粘到上面点保存。
  令牌只存在这台 Mac 上，抓取全程在本机完成，不经过 Muse 的服务器。
  令牌失效时页面会报 401，重新取一次即可。<br>抓取状态：{zsxq_status}</div>
</div>

<div style="{card}">
  <div style="{ttl}">🧩 外网与工具模块</div>
  <div style="{row}">
    <label><input type="checkbox"{_mod_chk['tunnel_enabled_mod']}
      onchange="setOpt('tunnel_enabled_mod=' + (this.checked ? '1' : '0'),
        this.checked ? '外网地址模块已启用' : '外网地址模块已关闭')"> 🌍 外网地址</label>
    <label><input type="checkbox"{_mod_chk['nodes_enabled']}
      onchange="setOpt('nodes_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '节点模块已启用' : '节点模块已关闭')"> 🔗 节点</label>
    <label><input type="checkbox"{_mod_chk['health_enabled']}
      onchange="setOpt('health_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '健康模块已启用' : '健康模块已关闭')"> 🩺 健康</label>
    <label><input type="checkbox"{_mod_chk['browser_enabled']}
      onchange="setOpt('browser_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '浏览器模块已启用' : '浏览器模块已关闭')"> 🌐 浏览器</label>
    <label><input type="checkbox"{_mod_chk['m1_enabled']}
      onchange="setOpt('m1_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? 'm1/m2双线池已启用' : 'm1/m2双线池已关闭')"> 🎯 m1/m2双线池</label>
    <label><input type="checkbox"{_mod_chk['update_enabled']}
      onchange="setOpt('update_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '半自动更新已启用' : '半自动更新已关闭')"> 🔄 半自动更新</label>
    <span style="color:#7286a0;font-size:12.5px">关掉后导航入口隐藏、页面不可访问</span>
  </div>
  <div style="{row}">
    <span>外网登录：</span>
    <label><input type="radio" name="pwmode" value="on"{pw_on_chk}> 有密码</label>
    <label><input type="radio" name="pwmode" value="off"{pw_off_chk}> 免密</label>
    <input id="webpw" type="password" placeholder="输入新密码"
      style="padding:8px 12px;border:1px solid #c8d2dd;border-radius:14px">
    <button onclick="fetch('/set-password',{{method:'POST',
      body:(document.querySelector('input[name=pwmode]:checked').value==='off'?'':document.getElementById('webpw').value)}}).then(()=>location.reload())"
      style="padding:8px 16px;border-radius:14px;border:none;background:#22344d;color:#fff;cursor:pointer">保存密码</button>
    <span style="color:#7286a0;font-size:12.5px">局域网免密，外网打开要输（用户名任意）</span>
  </div>
  <div style="{row}">
    <span>natapp Token：</span>
    <input id="natok" type="password" placeholder="粘贴 authtoken"
      style="padding:8px 12px;border:1px solid #c8d2dd;border-radius:14px;width:260px">
    <button onclick="fetch('/set-natapp-token',{{method:'POST',body:document.getElementById('natok').value}}).then(()=>location.reload())"
      style="padding:8px 16px;border-radius:14px;border:none;background:#22344d;color:#fff;cursor:pointer">保存 Token</button>
    <span style="color:#7286a0;font-size:12.5px">当前：{natok_status}；本地端口 8765</span>
  </div>
  <div style="{row}">
    <button onclick="fetch('/restart-tunnel',{{method:'POST'}}).then(()=>{{this.textContent='已重启，稍等刷新'}})"
      style="padding:8px 18px;border-radius:16px;border:none;background:#b91c1c;color:#fff;cursor:pointer;font-size:14px">↻ 重启隧道（换新地址）</button>
  </div>
</div>
<div style="{card}">
  <div style="{ttl}">📰 热门文章</div>
  <div style="{row}">
    <label><input type="checkbox"{art_en_chk}
      onchange="setOpt('art_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '热门文章已启用' : '热门文章已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后入口隐藏、不再自动抓取（已存数据还在）</span>
  </div>
  <div style="{row}">
    <span>淘股吧 Cookie（只存本机）：{tgb_tok_status}
      <input type="password" id="tgbtoken" style="{sel}width:260px"
        placeholder="粘贴整串 Cookie" autocomplete="off">
      <button onclick="saveTgbToken()"
        style="font-size:14px;padding:7px 16px;border:none;border-radius:18px;background:#1f3a5f;color:#fff;font-weight:bold;cursor:pointer">保存</button>
    </span>
    <span>自动抓取间隔（分钟）
      <input style="{sel}width:110px" list="artmins" value="{art_min}"
        onchange="setMin(this, 'art_min', 5, 240, '文章抓取间隔', ' 分钟')">
      <datalist id="artmins">{art_opts}</datalist>
    </span>
  </div>
  <div style="{row}">
    <span>韭研公社 Cookie（只存本机）：{jy_tok_status}
      <input type="password" id="jytoken" style="{sel}width:260px"
        placeholder="粘贴整串 Cookie" autocomplete="off">
      <button onclick="saveJyToken()"
        style="font-size:14px;padding:7px 16px;border:none;border-radius:18px;background:#1f3a5f;color:#fff;font-weight:bold;cursor:pointer">保存</button>
    </span>
    <span style="color:#7286a0;font-size:12.5px">雪球与上方「股票热榜」共用雪球令牌</span>
  </div>
  <div style="{tip}">三家各取热度前 20 篇：自动抓取（默认 30 分钟一趟）＋页面上可手动立即抓。Cookie 取法：电脑浏览器登录对应网站 → F12 → 「网络」→ 刷新 → 点第一条本域名请求 → 「标头」里 Cookie 整行复制粘过来。只存本机；失效时系统会弹通知提醒你更新。<br>抓取状态：{art_state_lines}</div>
</div>
<script>
function saveTgbToken() {{
  var v = document.getElementById('tgbtoken').value.trim();
  if (!v) {{ alert('先粘贴再保存'); return; }}
  setOpt('tgb_token=' + encodeURIComponent(v), '淘股吧 Cookie 已保存');
}}
function saveJyToken() {{
  var v = document.getElementById('jytoken').value.trim();
  if (!v) {{ alert('先粘贴再保存'); return; }}
  setOpt('jy_token=' + encodeURIComponent(v), '韭研公社 Cookie 已保存');
}}
</script>
<script>
function saveZsxqToken() {{
  var v = document.getElementById('zsxqtok').value.trim();
  if (!v) {{ alert('先粘贴令牌再保存'); return; }}
  setOpt('zsxq_token=' + encodeURIComponent(v), '星球令牌已保存');
}}
</script>
<div style="{card}">
  <div style="{ttl}">🔥 涨停复盘</div>
  <div style="{row}">
    <label><input type="checkbox"{zt_en_chk}
      onchange="setOpt('zt_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '涨停复盘模块已启用' : '涨停复盘模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后所有入口隐藏、页面停用（不只是停刷新）</span>
  </div>
  <div style="{row}">
    <label><input type="checkbox"{zt_chk}
      onchange="setOpt('zt_auto=' + (this.checked ? '1' : '0'),
        this.checked ? '涨停复盘自动刷新已开' : '涨停复盘自动刷新已关')"> 自动刷新</label>
    <span>间隔（秒，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="kplsecs2" value="{zt_sec}"
        onchange="setMin(this, 'zt_sec', 15, 1800, '涨停复盘刷新间隔', ' 秒')">
    </span>
  </div>
  <div style="{tip}">涨停简图／全部异动解析／一字异动解析三页签；数据为收盘后口径，
  盘中开自动刷新可看实时变化。页面顶栏也有同样的自动刷新开关。</div>
</div>
<div style="{card}">
  <div style="{ttl}">🏆 排行 TOP300</div>
  <div style="{row}">
    <label><input type="checkbox"{top_en_chk}
      onchange="setOpt('top_enabled=' + (this.checked ? '1' : '0'),
        this.checked ? '排行模块已启用' : '排行模块已关闭')"> <b>启用本模块</b></label>
    <span style="color:#7286a0;font-size:12.5px">关掉后所有入口隐藏、页面停用（不只是停刷新）</span>
  </div>
  <div style="{row}">
    <label><input type="checkbox"{top_chk}
      onchange="setOpt('top_auto=' + (this.checked ? '1' : '0'),
        this.checked ? '排行自动刷新已开' : '排行自动刷新已关')"> 自动刷新</label>
    <span>间隔（秒，可下拉选、也可直接填）
      <input style="{sel}width:110px" list="kplsecs2" value="{top_sec}"
        onchange="setMin(this, 'top_sec', 15, 1800, '排行刷新间隔', ' 秒')">
    </span>
  </div>
  <div style="{tip}">成交额／涨幅 TOP300（东方财富同源）；页面顶栏也有同样的自动刷新开关，
  改哪边都一样。</div>
</div>
<script>
function setOpt(q, msg) {{
  fetch('/settings/set?' + q).then(function() {{ showToast(msg); }});
}}
function setMin(el, key, lo, hi, label, unit) {{
  var v = parseFloat(String(el.value).replace(/[^0-9.]/g, ''));
  if (!v) {{ return; }}
  if (v < lo) v = lo;
  if (v > hi) v = hi;
  el.value = v;
  setOpt(key + '=' + v, label + '：' + v + unit);
}}
</script>"""
    return _page("⚙ 设置", "", "开关与频率改完即生效", inner)

def render_home():
    """主页渲染缓存：manifest/设置/磁贴没变就回缓存页（2026-11-09
    性能版；键含当天日期，防跨日不刷新）。"""
    ck = (datetime.now().strftime("%Y-%m-%d") + "|"
          + _mtime_key(manifest_path(), SETTINGS_PATH,
                       _tiles_path(), _TILE_ORDER_PATH))
    hit = _PAGE_CACHE.get("home")
    if hit and hit[0] == ck:
        return hit[1]
    html = _render_home_fresh()
    _PAGE_CACHE["home"] = (ck, html)
    return html


def _render_home_fresh():
    with LOCK:
        manifest = load_manifest()
    entries = sorted(_list_entries(manifest),
                     key=lambda e: (e["date"], e["time"]), reverse=True)
    groups = _grouped(entries)
    now = datetime.now()
    wd = ["星期一", "星期二", "星期三", "星期四", "星期五", "星期六",
          "星期日"][now.weekday()]
    _wx = _yanjiao_weather()
    dateline = f"{now:%Y-%m-%d} {wd} · 更新 {now:%H:%M}" + (f" · {_wx}" if _wx else "")
    if entries:
        latest = max(groups)
        sub = (f"今日 {len(groups[latest])} 份 · 历史 {len(groups)} 天 "
               f"{len(entries)} 份")
        list_inner = _datebar(latest, len(groups[latest])) \
            + _rows_html(groups[latest])
        older = [d for d in groups if d != latest]
        if older:
            list_inner += (
                f'<div class="foot" onclick="goNav(\'/history\')">'
                f'<span>🗂 历史报告（{len(older)} 天 · '
                f'{sum(len(groups[d]) for d in older)} 份）</span>'
                f'<span class="arrow">查看 →</span></div>')
    else:
        sub = "还没有报告，第一封到达后会自动出现"
        list_inner = ('<p style="padding:14px 22px 18px">还没有报告，'
                      '第一封到达后会自动出现在这里。</p>')
    _ut = load_tiles()
    _s = _load_settings()
    keyed = {}
    keyed["hist"] = (
        '<div class="tile" data-k="hist" onclick="goNav(\'/history\')">'
        '<div class="tileicon"><span class="ch">史</span></div>'
        '<div class="tilename">历史报告</div></div>')
    keyed["favs"] = (
        '<div class="tile" data-k="favs" onclick="goNav(\'/favs\')">'
        '<div class="tileicon"><span class="ch" '
        'style="color:#f5b301">★</span></div>'
        '<div class="tilename">收藏夹</div></div>')
    if _s.get("kpl_enabled", True):
        keyed["kpl"] = (
            '<div class="tile" data-k="kpl" onclick="goNav(\'/kpl\')">'
            '<div class="tileicon"><span class="ch">盘</span></div>'
            '<div class="tilename">开盘啦数据</div></div>')
    if _s.get("news_enabled", True):
        keyed["news"] = (
            '<div class="tile" data-k="news" onclick="goNav(\'/news\')">'
            '<div class="tileicon"><span class="ch">讯</span></div>'
            '<div class="tilename">东财快讯</div></div>')
    for i, t in enumerate(_ut):
        keyed["u:" + (t.get("url") or "")] = _tile_html(t, i)
    if _s.get("zt_enabled", True):
        keyed["zt"] = (
            '<div class="tile" data-k="zt" onclick="goNav(\'/zt\')">'
            '<div class="tileicon"><span class="ch">停</span></div>'
            '<div class="tilename">涨停复盘</div></div>')
    if _s.get("top_enabled", True):
        keyed["top"] = (
            '<div class="tile" data-k="top" onclick="goNav(\'/top\')">'
            '<div class="tileicon"><span class="ch">榜</span></div>'
            '<div class="tilename">排行TOP</div></div>')
    if _s.get("hot_enabled", True):
        keyed["hot"] = (
            '<div class="tile" data-k="hot" onclick="goNav(\'/hot\')">'
            '<div class="tileicon"><span class="ch">热</span></div>'
            '<div class="tilename">股票热榜</div></div>')
    if _s.get("art_enabled", True):
        keyed["art"] = (
            '<div class="tile" data-k="art" onclick="goNav(\'/art\')">'
            '<div class="tileicon"><span class="ch">文</span></div>'
            '<div class="tilename">热门文章</div></div>')
    keyed["settings"] = (
        '<div class="tile" data-k="settings" '
        'onclick="goNav(\'/settings\')">'
        '<div class="tileicon"><span class="ch">⚙</span></div>'
        '<div class="tilename">设置</div></div>')
    _order = _load_tile_order()
    _seq = [k for k in _order if k in keyed]
    _seq += [k for k in keyed if k not in _seq]
    grid_inner = "".join(keyed[k] for k in _seq) + (
        '<div class="tile" data-k="add" onclick="tileAdd()">'
        '<div class="tileicon add">＋</div>'
        '<div class="tilename">添加</div></div>')
    return f"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8">
<title>选股报告 · 导航主页</title>
<style>{_PAGE_CSS}{_NAV_CSS}</style></head><body>
<div class="navwrap">
  <div class="navtop"><div class="navttl">📈 选股报告 · 导航</div>
  <div class="navdate" id="navdate">{dateline}</div></div>
  <div class="modes">
    <span class="mode on" data-m="report"
      onclick="setMode('report')">搜报告</span>
    <span class="mode" data-m="web"
      onclick="setMode('web')">搜全网</span>
  </div>
  <form class="navsearch" onsubmit="return navSearch(this)">
    <input id="navq" type="text" autocomplete="off"
      placeholder="搜报告：股票名、代码、任意关键词…">
  </form>
  <div class="appcard" onclick="goNav('/report')">
    <div class="appicon">📈</div>
    <div><div class="appname">报告列表</div>
    <div class="appsub">{sub}</div></div>
    <div class="apparrow">›</div>
  </div>
  <div class="tilepanel">
  <div class="grid" id="grid">{grid_inner}</div>
  <div class="editrow"><span class="editbtn" id="editbtn"
    onclick="toggleEdit()">编辑快捷方式</span></div>
  </div>
</div>
<div class="card listcard">{list_inner}</div>
<div class="toast" id="toast"></div>
<button class="grabbtn" id="grabbtn" data-tip="先复制文章链接，再点这里：抓取正文＋评论，存进报告列表"
  onclick="grabArticle()">🔗 抓文章</button>
<button class="fetchbtn" id="fetchbtn" data-tip="立即拉取最新报告邮件（最近 5 封）"
  onclick="manualFetch()">↻ 获取邮件</button>
<button class="quitbtn" onclick="goNav('/home')">🏠 主页</button>
<script>{_NAV_JS}</script>
<script>
setInterval(function(){{fetch('/weather.json').then(function(r){{return r.json()}}).then(function(j){{
  var el=document.getElementById('navdate'); if(!el||!j.wx) return;
  var n=new Date(),p=function(x){{return (x<10?'0':'')+x}};
  var wd=['星期日','星期一','星期二','星期三','星期四','星期五','星期六'][n.getDay()];
  el.textContent=n.getFullYear()+'-'+p(n.getMonth()+1)+'-'+p(n.getDate())+' '+wd+' · 更新 '+p(n.getHours())+':'+p(n.getMinutes())+' · '+j.wx;
}}).catch(function(){{}})}},600000);
</script>
</body></html>"""


SHELL_HTML = r"""<!DOCTYPE html>
<html lang="zh"><head><meta charset="utf-8">
<title>Muse 选股报告</title>
<style>
* { box-sizing: border-box; }
html, body { height: 100%; }
body { margin:0; font-family:'PingFang SC','Microsoft YaHei',sans-serif;
       background:#e8edf3; display:flex; flex-direction:column; }
#tabs { display:flex; align-items:flex-end; gap:6px;
        background:#152a45;
        padding:8px 10px 0; overflow-x:auto; flex:none; }
.tab { flex:none; display:flex; align-items:center; gap:8px;
       max-width:300px; background:rgba(255,255,255,.18); color:#fff;
       font-size:14px; font-weight:bold; padding:8px 14px;
       border-radius:10px 10px 0 0; cursor:pointer; }
.tab.active { background:#e8edf3; color:#1f3a5f; }
.tab .t { overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.tab .x { opacity:.7; padding:0 3px; font-size:13px; }
.tab .x:hover { opacity:1; }
.tab { -webkit-user-select:none; user-select:none; cursor:grab; }
.tab.dragging { opacity:.45; }
.tab.pinned .t::before { content:'📌'; font-size:10px;
  margin-right:3px; }
#ctxmenu { position:fixed; z-index:9999; background:#fff;
  color:#1c2733; border:1px solid #c9d4e0; border-radius:10px;
  box-shadow:0 10px 30px rgba(10,25,47,.35); padding:5px;
  min-width:136px; display:none; font-size:14px;
  font-family:'PingFang SC','Microsoft YaHei',sans-serif; }
#ctxmenu div { padding:7px 14px; border-radius:6px; cursor:pointer;
  white-space:nowrap; }
#ctxmenu div:hover { background:#eaf1fa; }
#ctxmenu div.dis { color:#9aa7b4; cursor:default; }
#ctxmenu div.dis:hover { background:transparent; }
#frames { flex:1; position:relative; }
.addbtn { flex:none; align-self:center; margin:0 2px 4px 4px;
          background:rgba(255,255,255,.18); color:#fff; font-size:17px;
          font-weight:bold; width:30px; height:30px; line-height:30px;
          text-align:center; border-radius:50%; cursor:pointer; }
.addbtn:hover { background:rgba(255,255,255,.35); }
iframe { position:absolute; inset:0; width:100%; height:100%;
         border:0; background:#e8edf3; }
</style></head><body>
<div id="tabs"></div>
<div id="frames"></div>
<script>
var seq = 0;
var addBtn = null;
var tabsEl = document.getElementById('tabs');
var framesEl = document.getElementById('frames');
function frameLoaded(id, fr) {
  fr.dataset.loadts = String(Date.now());
  try {
    var pn = fr.contentWindow.location.pathname;
    var u = pn + fr.contentWindow.location.search;
    if (u && u !== 'about:blank' && pn !== '/jump' && pn !== '/fs') {
      fr.dataset.expected = u;
    }
  } catch (e) {}
  syncTitle(id, fr);
}
function replaceFrame(fr, url) {
  var nf = document.createElement('iframe');
  nf.dataset.fid = fr.dataset.fid;
  nf.dataset.expected = url;
  nf.dataset.loadts = String(Date.now());
  nf.allowFullscreen = true;
  nf.addEventListener('load', function() {
    frameLoaded(fr.dataset.fid, nf);
  });
  nf.style.display = fr.style.display;
  fr.parentNode.insertBefore(nf, fr);
  fr.remove();
  nf.src = url;
  return nf;
}
function probeDead(fr) {
  try {
    var pn = fr.contentWindow.location.pathname;
    var href = fr.contentWindow.location.href;
    if (pn === '/jump' || pn === '/fs' || href === 'about:blank' ||
        href === '') {
      return true;
    }
    var doc = fr.contentDocument;
    if (doc && doc.readyState === 'complete' &&
        (!doc.body || doc.body.childElementCount === 0)) {
      return true;
    }
  } catch (e) { return true; }
  return false;
}
var healConfirm = {};
function healFrame(fr) {
  var exp = fr.dataset.expected;
  if (!exp || exp.indexOf('/jump') === 0 || exp.indexOf('/fs') === 0) {
    return;
  }
  if (Date.now() - (Number(fr.dataset.loadts) || 0) < 2500) return;
  var fid = fr.dataset.fid;
  if (!probeDead(fr)) {
    if (healConfirm[fid]) {
      clearTimeout(healConfirm[fid].timer);
      delete healConfirm[fid];
    }
    return;
  }
  // v97：判死不立即换帧——窗口刚切回前台时 WebView 内容进程还在
  // 恢复，探针会瞬时抛错误判死帧；先挂起，900ms 后复探一次，
  // 两次都判死才 replaceFrame（真死页照样自愈，只晚不到 1 秒）。
  if (healConfirm[fid]) return;
  var rec = { el: fr, loadts: fr.dataset.loadts, timer: null };
  rec.timer = setTimeout(function() {
    delete healConfirm[fid];
    var cur = null;
    document.querySelectorAll('#frames iframe').forEach(function(f) {
      if (f.dataset.fid === fid) cur = f;
    });
    if (!cur || cur !== rec.el || cur.dataset.loadts !== rec.loadts) {
      return;
    }
    if (cur.dataset.expected !== exp) return;
    if (probeDead(cur)) replaceFrame(cur, exp);
  }, 900);
  healConfirm[fid] = rec;
}
function healActive() {
  var act = document.querySelector('.tab.active');
  if (!act) return;
  document.querySelectorAll('#frames iframe').forEach(function(f) {
    if (f.dataset.fid === act.dataset.id) healFrame(f);
  });
}
var healTimer = null;
function scheduleHealActive() {
  // v97：focus 与 visibilitychange 常同时触发且紧跟窗口恢复期，
  // 合并成一次、延迟 1500ms 再探活，避开 WebView 恢复瞬时误判。
  if (healTimer) return;
  healTimer = setTimeout(function() {
    healTimer = null;
    healActive();
  }, 1500);
}
document.addEventListener('visibilitychange', function() {
  if (document.visibilityState === 'visible') scheduleHealActive();
});
window.addEventListener('focus', scheduleHealActive);
function activate(id) {
  document.querySelectorAll('.tab').forEach(function(t) {
    t.classList.toggle('active', t.dataset.id === id);
  });
  document.querySelectorAll('#frames iframe').forEach(function(f) {
    f.style.display = (f.dataset.fid === id) ? 'block' : 'none';
    if (f.dataset.fid === id) healFrame(f);
  });
}
function closeTab(id) {
  var tab = null, fr = null, wasActive = false;
  document.querySelectorAll('.tab').forEach(function(t) {
    if (t.dataset.id === id) { tab = t; wasActive = t.classList.contains('active'); }
  });
  document.querySelectorAll('#frames iframe').forEach(function(f) {
    if (f.dataset.fid === id) fr = f;
  });
  var wasPinned = !!(tab && tab.classList.contains('pinned'));
  if (tab) tab.remove();
  if (wasPinned) savePins();
  if (fr) fr.remove();
  if (wasActive) {
    var rest = tabsEl.querySelectorAll('.tab');
    if (rest.length) activate(rest[rest.length - 1].dataset.id);
  }
}
function syncTitle(id, fr) {
  var tab = null;
  document.querySelectorAll('.tab').forEach(function(t) {
    if (t.dataset.id === id) tab = t;
  });
  if (!tab) return;
  var path = '', f = '';
  try {
    path = fr.contentWindow.location.pathname;
    f = new URLSearchParams(fr.contentWindow.location.search).get('f') || '';
  } catch (e) { return; }
  // 去重标记只认「这个标签此刻正显示的报告」：一旦标签回到列表等
  // 非报告页就清掉，否则先点行打开过的报告会被误判「已开着」，
  // 再点「在新标签打开」只激活当前标签、看起来没反应
  if (path !== '/view') tab.dataset.src = '';
  var label = null;
  if (path === '/' || path === '/report') label = '🏠 报告列表';
  else if (path === '/kpl') label = '📊 开盘啦数据';
  else if (path === '/settings') label = '⚙ 设置';
  else if (path === '/news') label = '📰 东财快讯';
  else if (path === '/zt') label = '🔥 涨停复盘';
  else if (path === '/top') label = '🏆 排行TOP';
  else if (path === '/hot') label = '🔥 股票热榜';
  else if (path === '/art') label = '📰 热门文章';
  else if (path === '/zsxq') {
    var gq = '';
    try { gq = new URLSearchParams(fr.contentWindow.location.search).get('g') || ''; } catch (e) {}
    label = '🪐 星球投研';
  }
  else if (path === '/favs') label = '⭐ 收藏夹';
  else if (path === '/fav') label = '⭐ 收藏';
  else if (path === '/home') label = '🏠 主页';
  else if (path === '/search') label = '🔍 搜索结果';
  else if (path === '/history') label = '🗂 历史报告';
  else if (path === '/view') {
    if (f) tab.dataset.src = f;
    var nav = null;
    try {
      nav = fr.contentDocument.querySelector('div[style*="sticky"] span');
    } catch (e) {}
    if (nav && nav.textContent) label = nav.textContent;
    else if (f) {
      label = f.split('/').pop().replace(/\.html$/, '')
               .replace(/^\d{4}_/, '').replace(/-正文$/, '');
    }
  }
  if (label) {
    var t = tab.querySelector('.t');
    if (t) { t.textContent = label; t.title = label; }
  }
}
function makeTab(id, title, src, closable) {
  var tab = document.createElement('div');
  tab.className = 'tab';
  tab.dataset.id = id;
  var t = document.createElement('span');
  t.className = 't';
  t.textContent = title;
  t.title = title;
  tab.appendChild(t);
  if (closable) {
    var x = document.createElement('span');
    x.className = 'x';
    x.textContent = '✕';
    x.title = '关闭这个标签';
    x.addEventListener('click', function(ev) {
      ev.stopPropagation();
      closeTab(id);
    });
    tab.appendChild(x);
  }
  tab.addEventListener('click', function() { activate(id); });
  tab.addEventListener('contextmenu', function(ev) {
    ev.preventDefault();
    activate(id);
    showCtx(id, ev.clientX, ev.clientY);
  });
  if (id !== 'home') tabDragInit(tab, id);
  if (addBtn) tabsEl.insertBefore(tab, addBtn);
  else tabsEl.appendChild(tab);
  var fr = document.createElement('iframe');
  fr.dataset.fid = id;
  fr.dataset.expected = src || '';
  fr.dataset.loadts = String(Date.now());
  fr.allowFullscreen = true;
  fr.addEventListener('load', function() { frameLoaded(id, fr); });
  if (src) fr.src = src;
  fr.style.display = 'none';
  framesEl.appendChild(fr);
  return tab;
}
function museTabTarget(f) {
  // v88：算 museTab 消息的 [去重键, 标签地址]。发送方传原始文件
  // 相对路径（报告行、/srclink、lua 唤窗）时按老规矩拼 /view 地址；
  // 传的已是站内完整地址（以 / 开头，如星球页 HTML 按钮的
  // /view?f=…&panel=1&embed=1、收藏按钮的 /fav?f=…）时直接拿它当
  // 标签地址——旧版不分类型再套一层 /view?f=，拼成
  // /view?f=%2Fview%3F… → 服务端落到裸 404 空体、标签全空白，
  // 标题也被 syncTitle 从怪 f 里拼成原始地址（v88 修）。
  // /view 地址的去重键还原成其 f 参数，与按相对路径打开时一致。
  if (f && f.charAt(0) === '/') {
    var key = f;
    if (f.indexOf('/view?') === 0) {
      try {
        var q = new URLSearchParams(f.slice(6));
        if (q.get('f')) key = q.get('f');
      } catch (e) {}
    }
    return [key, f];
  }
  return [f, '/view?f=' + encodeURIComponent(f) + '&panel=1&embed=1'];
}
function openTab(f, title) {
  var tg = museTabTarget(f);
  var key = tg[0];
  var found = null;
  document.querySelectorAll('.tab').forEach(function(t) {
    if (t.dataset.src === key) found = t;
  });
  if (found) { activate(found.dataset.id); return; }
  var id = 't' + (++seq);
  var tab = makeTab(id, title || '报告', tg[1], true);
  tab.dataset.src = key;
  activate(id);
}
window.addEventListener('message', function(e) {
  if (e.origin !== location.origin) return;
  var d = e.data || {};
  if (d.museTab) openTab(d.museTab, d.museTitle);
});
var ctxMenu = document.createElement('div');
ctxMenu.id = 'ctxmenu';
document.body.appendChild(ctxMenu);
function hideCtx() { ctxMenu.style.display = 'none'; }
document.addEventListener('click', hideCtx);
document.addEventListener('keydown', function(e) {
  if (e.key === 'Escape') hideCtx();
});
function tabById(id) {
  var t = null;
  document.querySelectorAll('.tab').forEach(function(x) {
    if (x.dataset.id === id) t = x;
  });
  return t;
}
var dragTabId = null;
function tabDragInit(tab, id) {
  tab.draggable = true;
  tab.addEventListener('dragstart', function(ev) {
    dragTabId = id;
    tab.classList.add('dragging');
    try {
      ev.dataTransfer.effectAllowed = 'move';
      ev.dataTransfer.setData('text/plain', id);
    } catch (e) {}
  });
  tab.addEventListener('dragend', function() {
    dragTabId = null;
    tab.classList.remove('dragging');
    savePins();
  });
  tab.addEventListener('dragover', function(ev) {
    if (!dragTabId || dragTabId === id) return;
    ev.preventDefault();
    var dragEl = tabById(dragTabId);
    if (!dragEl || dragEl === tab) return;
    var rect = tab.getBoundingClientRect();
    var after = (ev.clientX - rect.left) > rect.width / 2;
    if (after) tabsEl.insertBefore(dragEl, tab.nextSibling);
    else tabsEl.insertBefore(dragEl, tab);
  });
}
function frameById(id) {
  var f = null;
  document.querySelectorAll('#frames iframe').forEach(function(x) {
    if (x.dataset.fid === id) f = x;
  });
  return f;
}
function savePins() {
  var pins = [];
  document.querySelectorAll('.tab.pinned').forEach(function(t) {
    var fr = frameById(t.dataset.id);
    if (!fr) return;
    var src = '';
    try {
      src = fr.contentWindow.location.pathname +
            fr.contentWindow.location.search;
    } catch (e) {}
    if (src) pins.push(src);
  });
  try {
    localStorage.setItem('musePinnedTabs', JSON.stringify(pins));
  } catch (e) {}
}
function setPinned(id, on) {
  var t = tabById(id);
  if (!t) return;
  t.classList.toggle('pinned', on);
  savePins();
}
function showCtx(id, x, y) {
  var t = tabById(id);
  if (!t) return;
  var pinned = t.classList.contains('pinned');
  var closable = !!t.querySelector('.x');
  ctxMenu.innerHTML = '';
  function item(label, fn, dis) {
    var d = document.createElement('div');
    d.textContent = label;
    if (dis) d.className = 'dis';
    else d.addEventListener('click', function(ev) {
      ev.stopPropagation();
      hideCtx();
      fn();
    });
    ctxMenu.appendChild(d);
  }
  item('↻ 刷新标签', function() {
    var fr = frameById(id);
    if (!fr) return;
    var url = '';
    try {
      url = fr.contentWindow.location.pathname +
            fr.contentWindow.location.search;
    } catch (e) {}
    if (!url || url.indexOf('/jump') === 0 ||
        url.indexOf('/fs') === 0) {
      url = fr.dataset.expected || '';
    }
    if (url) replaceFrame(fr, url);
  });
  item('⧉ 复制标签', function() {
    var fr = frameById(id), src = '';
    try {
      src = fr.contentWindow.location.pathname +
            fr.contentWindow.location.search;
    } catch (e) {}
    if (!src) src = fr ? fr.src : '';
    var nid = 't' + (++seq);
    makeTab(nid, t.querySelector('.t').textContent, src, closable);
  });
  if (id !== 'home') {
    item(pinned ? '📌 取消固定' : '📌 固定标签', function() {
      setPinned(id, !pinned);
    });
  }
  if (closable) {
    item('✕ 关闭标签', function() { closeTab(id); });
  }
  var others = 0;
  document.querySelectorAll('.tab').forEach(function(o) {
    if (o.dataset.id !== id && o.dataset.id !== 'home' &&
        o.querySelector('.x') && !o.classList.contains('pinned')) {
      others++;
    }
  });
  item('✕ 关闭其他', function() {
    var ids = [];
    document.querySelectorAll('.tab').forEach(function(o) {
      if (o.dataset.id !== id && o.dataset.id !== 'home' &&
          o.querySelector('.x') && !o.classList.contains('pinned')) {
        ids.push(o.dataset.id);
      }
    });
    ids.forEach(function(x) { closeTab(x); });
  }, others === 0);
  item('✕ 关闭所有', function() {
    var ids = [];
    document.querySelectorAll('.tab').forEach(function(o) {
      if (o.dataset.id !== 'home' && o.querySelector('.x') &&
          !o.classList.contains('pinned')) {
        ids.push(o.dataset.id);
      }
    });
    ids.forEach(function(x) { closeTab(x); });
    activate(id !== 'home' && tabById(id) ? id : 'home');
  });
  ctxMenu.style.display = 'block';
  var w = ctxMenu.offsetWidth, h = ctxMenu.offsetHeight;
  ctxMenu.style.left = Math.min(x, window.innerWidth - w - 6) + 'px';
  ctxMenu.style.top = Math.min(y, window.innerHeight - h - 6) + 'px';
}
addBtn = document.createElement('div');
addBtn.className = 'addbtn';
addBtn.textContent = '＋';
addBtn.title = '开一个新标签（报告列表）';
addBtn.addEventListener('click', function() {
  var id = 't' + (++seq);
  makeTab(id, '🏠 报告列表', '/report?panel=1&embed=1', true);
  activate(id);
});
tabsEl.appendChild(addBtn);
makeTab('home', '🏠 主页', '/home?panel=1&embed=1', false);
activate('home');
try {
  var savedPins = JSON.parse(
    localStorage.getItem('musePinnedTabs') || '[]');
  savedPins.forEach(function(src) {
    if (!src || src.indexOf('/home') === 0) return;
    var id = 't' + (++seq);
    var tb = makeTab(id, '📌 标签', src, true);
    tb.classList.add('pinned');
  });
} catch (e) {}
// v90：通知点击直达的壳侧消费。待开项由通知 helper 登记到服务
// （/pending-open/set），壳每 4 秒、以及窗口获得焦点/变可见时查
// 一次 /pending-open/take（读到即清、一次性）：f=报告相对路径走
// openTab（已开着同份报告时只激活那个标签），u=站内页面新开一个
// 标签。壳没开着时待开项留存在服务侧，下次壳打开立刻被消费；
// 超过 30 分钟服务端自动作废。take 是动作端点，只 fetch、绝不
// 把它当地址导航过去（v53 防污染）。
function consumePendingOpen() {
  fetch('/pending-open/take', {cache: 'no-store'})
    .then(function(r) { return r.json(); })
    .then(function(d) {
      if (!d) return;
      if (d.f) {
        openTab(d.f, '');
      } else if (d.u) {
        var id = 't' + (++seq);
        makeTab(id, '打开中…', d.u, true);
        activate(id);
      }
    })
    .catch(function() {});
}
setInterval(consumePendingOpen, 4000);
window.addEventListener('focus', consumePendingOpen);
document.addEventListener('visibilitychange', function() {
  if (document.visibilityState === 'visible') consumePendingOpen();
});
consumePendingOpen();
</script>
</body></html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _auth_ok(self):
        """v104ab（2026-12-16）：公网访问密码。config 设
        web_password 后，非局域网来源须 Basic 登录（用户名任意）；
        本机/局域网直连不拦。"""
        # v104au（2026-12-16 用户定）：外网访问日志
        _cf_ip = self.headers.get("CF-Connecting-IP") or (
            "natapp" if "natapp" in (self.headers.get("Host") or "")
            else None)
        if _cf_ip:
            try:
                with open(os.path.join(APP_DIR, "access.log"), "a",
                          encoding="utf-8") as _lf:
                    _lf.write(f"{datetime.now(LOCAL_TZ):%Y-%m-%d %H:%M:%S}"
                              f" {_cf_ip} {self.command} {self.path}\n")
            except OSError:
                pass
        pw = (CFG or {}).get("web_password") or ""
        if not pw:
            return True
        # 经 Cloudflare Tunnel 进来的请求源 IP 是本机，
        # 靠 CF 头识别，一律要密码
        if _cf_ip:
            ip = "cf"
        else:
            ip = self.client_address[0]
        if ip.startswith(("127.", "192.168.", "10.", "172.16.",
                          "172.17.", "172.18.", "172.19.", "172.2",
                          "172.30.", "172.31.", "::1")):
            return True
        hdr = self.headers.get("Authorization") or ""
        if hdr.startswith("Basic "):
            try:
                dec = base64.b64decode(hdr[6:]).decode("utf-8", "replace")
                if dec.split(":", 1)[-1] == pw:
                    return True
            except Exception:
                pass
        self.send_response(401)
        self.send_header("WWW-Authenticate", 'Basic realm="reports"')
        self.end_headers()
        self.wfile.write("需要登录".encode())
        return False


    def _update_gate_ok(self):
        """外网更新须过设置密码门（与设置同级）；本机/局域网免密。"""
        _spw = (CFG or {}).get("settings_password") or ""
        if not _spw:
            return True
        if not (self.headers.get("CF-Connecting-IP") or
                "natapp" in (self.headers.get("Host") or "")):
            return True
        _tok = hashlib.sha256(("settings:" + _spw).encode()).hexdigest()
        return ("settings_ok=" + _tok) in (
            self.headers.get("Cookie") or "")

    def do_POST(self):
        if not self._auth_ok():
            return
        parsed = urlparse(self.path)
        if parsed.path in ("/update/apply", "/update/dismiss"):
            if not self._update_gate_ok():
                data = json.dumps(
                    {"ok": False,
                     "error": "外网更新须先在设置页输入设置密码"},
                    ensure_ascii=False).encode("utf-8")
                self.send_response(403)
                self.send_header("Content-Type",
                                 "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data); return
            if parsed.path == "/update/dismiss":
                st = _update_state()
                st["dismissed_until"] = time.time() + 24 * 3600
                _save_update_state(st)
                payload = {"ok": True}
            else:
                payload = _apply_update()
            data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers(); self.wfile.write(data); return
        if parsed.path == "/settings-unlock":
            n = int(self.headers.get("Content-Length") or 0)
            body = self.rfile.read(n).decode("utf-8", "replace")
            pw = (parse_qs(body).get("pw") or [""])[0]
            _spw = (CFG or {}).get("settings_password") or ""
            if _spw and pw == _spw:
                import hashlib as _hl
                _tok = _hl.sha256(("settings:" + _spw).encode()).hexdigest()
                self.send_response(302)
                self.send_header("Location", "/settings")
                self.send_header("Set-Cookie",
                                 "settings_ok=" + _tok + "; Path=/; "
                                 "Max-Age=864000; HttpOnly")
                self.end_headers()
            else:
                self.send_response(302)
                self.send_header("Location", "/settings")
                self.end_headers()
            return
        if parsed.path == "/set-natapp-token":
            n = int(self.headers.get("Content-Length") or 0)
            tok = self.rfile.read(min(n, 4096)).decode(
                "utf-8", "replace").strip()
            CFG["natapp_token"] = tok
            try:
                cfg = load_json(CONFIG_PATH, {}) or {}
                cfg["natapp_token"] = tok
                with open(CONFIG_PATH, "w", encoding="utf-8") as fh:
                    json.dump(cfg, fh, ensure_ascii=False, indent=2)
            except Exception:
                pass
            self.send_response(204); self.end_headers(); return
        if parsed.path == "/set-password":
            n = int(self.headers.get("Content-Length") or 0)
            pw = self.rfile.read(min(n, 4096)).decode("utf-8", "replace").strip()
            CFG["web_password"] = pw
            try:
                cfg = load_json(CONFIG_PATH, {}) or {}
                cfg["web_password"] = pw
                with open(CONFIG_PATH, "w", encoding="utf-8") as fh:
                    json.dump(cfg, fh, ensure_ascii=False, indent=2)
            except Exception:
                    pass
            self.send_response(204); self.end_headers(); return
        if parsed.path == "/restart-tunnel":
            p = _TUNNEL_PROC[0]
            if p is not None:
                try:
                    p.terminate()
                except Exception:
                    pass
            self.send_response(204); self.end_headers(); return
        if parsed.path == "/xq/sync":
            try:
                n = int(self.headers.get("Content-Length") or 0)
                raw = self.rfile.read(min(n, 4 * 1024 * 1024))
                d = json.loads(raw.decode("utf-8", "replace"))
                nr, na = _xq_sync_save(d.get("rank"), d.get("timeline"))
                payload = {"ok": True, "rank": nr, "articles": na}
            except Exception as e:
                payload = {"ok": False, "error": str(e)[:100]}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/annot/save", "/annot/upload"):
            try:
                n = int(self.headers.get("Content-Length") or 0)
                raw = self.rfile.read(min(n, 9 * 1024 * 1024))
                d = json.loads(raw.decode("utf-8", "replace"))
                if parsed.path == "/annot/save":
                    key = str(d.get("key") or "")[:600]
                    if not key:
                        raise ValueError("no key")
                    _annot_put(key, d.get("hl") or [], d.get("cm") or [])
                    payload = {"ok": True}
                else:
                    ext = re.sub(r"[^a-z0-9]", "",
                                 str(d.get("ext") or "png").lower())[:5]
                    if ext not in ("png", "jpg", "gif", "webp"):
                        ext = "png"
                    blob = base64.b64decode(d.get("data") or "")
                    if not blob or len(blob) > 6 * 1024 * 1024:
                        raise ValueError("bad image")
                    os.makedirs(ANNOT_IMG_DIR, exist_ok=True)
                    name = (f"{int(time.time() * 1000)}-"
                            f"{hashlib.md5(blob).hexdigest()[:8]}.{ext}")
                    with open(os.path.join(ANNOT_IMG_DIR, name),
                              "wb") as f:
                        f.write(blob)
                    payload = {"ok": True, "name": name}
            except Exception as e:
                payload = {"ok": False, "error": str(e)[:100]}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        self.send_response(404)
        self.end_headers()

    def do_GET(self):
        if not self._auth_ok():
            return
        parsed = urlparse(self.path)
        if parsed.path == "/update/status":
            st = _update_state()
            payload = {"version": VERSION,
                       "status": st.get("status"),
                       "available": (st.get("version")
                                     if st.get("status") == "available"
                                     else None)}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers(); self.wfile.write(data); return
        if parsed.path == "/annot/get":
            key = parse_qs(parsed.query).get("key", [""])[0]
            data = json.dumps(_annot_get(key),
                              ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path.startswith("/annot-img/"):
            name = os.path.basename(parsed.path[len("/annot-img/"):])
            fp = os.path.join(ANNOT_IMG_DIR, name)
            if name and os.path.isfile(fp):
                with open(fp, "rb") as fh:
                    data = fh.read()
                self.send_response(200)
                self.send_header(
                    "Content-Type",
                    {".png": "image/png", ".jpg": "image/jpeg",
                     ".gif": "image/gif",
                     ".webp": "image/webp"}.get(
                         os.path.splitext(name)[1].lower(),
                         "application/octet-stream"))
                self.send_header("Cache-Control",
                                 "public, max-age=604800")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
            else:
                self.send_response(404)
                self.end_headers()
            return
        if parsed.path in ("/", "/report", "/history"):
            html = (render_index() if parsed.path in ("/", "/report")
                    else render_history()).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html)))
            self.end_headers()
            self.wfile.write(html)
            return
        if parsed.path == "/grab":
            payload = grab_article((parse_qs(parsed.query).get('url') or [None])[0])
            data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/api/count":
            with LOCK:
                n = len(load_manifest())
            data = json.dumps({"count": n}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/fetch", "/fetch-status"):
            if parsed.path == "/fetch":
                started = trigger_fetch()
                payload = {"started": started,
                           "running": FETCH_STATE["running"]}
            else:
                payload = FETCH_STATE
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/del":
            rel = parse_qs(parsed.query).get("f", [""])[0]
            payload = {"ok": delete_entry(rel)}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/fav/cat/new", "/fav/cat/rename",
                           "/fav/cat/del"):
            qs = parse_qs(parsed.query)
            payload = {"ok": False, "error": "参数不对"}
            with LOCK:
                mlist = load_manifest()
                cats = _fav_cats(mlist)
                if parsed.path == "/fav/cat/new":
                    name = _fav_cat_clean(qs.get("name", [""])[0])
                    if not name:
                        payload = {"ok": False,
                                   "error": "分类名不能为空"}
                    elif name in cats:
                        payload = {"ok": False, "error": "已有这个分类"}
                    else:
                        reg = _fav_cats()
                        reg.append(name)
                        _fav_cats_save(reg)
                        payload = {"ok": True}
                elif parsed.path == "/fav/cat/rename":
                    frm = _fav_cat_clean(qs.get("from", [""])[0])
                    to = _fav_cat_clean(qs.get("to", [""])[0])
                    if frm and to and frm in cats and to not in cats:
                        for e in mlist:
                            if e.get("fav") == frm:
                                e["fav"] = to
                        save_manifest(mlist)
                        reg = [to if c == frm else c
                               for c in _fav_cats()]
                        if to not in reg:
                            reg.append(to)
                        _fav_cats_save(reg)
                        payload = {"ok": True}
                    else:
                        payload = {"ok": False,
                                   "error": "改名失败：原分类不存在，"
                                            "或新名已被占用"}
                else:
                    name = _fav_cat_clean(qs.get("name", [""])[0])
                    if name in cats:
                        for e in mlist:
                            if e.get("fav") == name:
                                e.pop("fav", None)
                        save_manifest(mlist)
                        _fav_cats_save(
                            [c for c in _fav_cats() if c != name])
                        payload = {"ok": True}
                    else:
                        payload = {"ok": False, "error": "没有这个分类"}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/fav":
            qs = parse_qs(parsed.query)
            data = render_fav_chooser(
                qs.get("f", [""])[0], _nav_suffix(qs)).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/fav/set":
            qs = parse_qs(parsed.query)
            rel = qs.get("f", [""])[0]
            cat = (qs.get("cat", [""])[0] or "").strip()[:24]
            with LOCK:
                mlist = load_manifest()
                for e in mlist:
                    if rel in (e.get("full"), e.get("body")):
                        if cat:
                            e["fav"] = cat
                        else:
                            e.pop("fav", None)
                        break
                save_manifest(mlist)
            suffix = _nav_suffix(qs)
            self.send_response(302)
            self.send_header("Location",
                             "/favs" + (("?" + suffix[1:])
                                        if suffix else ""))
            self.end_headers()
            return
        if parsed.path in ("/download/apk", "/download/windows"):
            fn = ("xuangu-reports.apk" if parsed.path.endswith("apk")
                  else "xuangu-reports.exe")
            fp = os.path.join(APP_DIR, fn)
            if not os.path.isfile(fp):
                self.send_response(404); self.end_headers(); return
            with open(fp, "rb") as fh:
                data = fh.read()
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition",
                             f'attachment; filename="{fn}"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/browser":
            if not _load_settings().get("browser_enabled", True):
                data = _page("模块已关闭", "", "", "").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data); return
            # v104az：浏览器页单独密码（config browser_password）
            _bpw = (CFG or {}).get("browser_password") or ""
            if _bpw and (self.headers.get("CF-Connecting-IP") or
                         "natapp" in (self.headers.get("Host") or "")):
                _ok = False
                _hdr = self.headers.get("Authorization") or ""
                if _hdr.startswith("Basic "):
                    try:
                        _dec = base64.b64decode(_hdr[6:]).decode(
                            "utf-8", "replace")
                        _ok = _dec.split(":", 1)[-1] in (
                            _bpw, (CFG or {}).get("web_password") or "")
                    except Exception:
                        pass
                if not _ok:
                    self.send_response(401)
                    self.send_header("WWW-Authenticate",
                                     'Basic realm="browser"')
                    self.end_headers()
                    return
            q = parse_qs(parsed.query)
            data = render_browser((q.get("url") or [""])[0]).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/health":
            if not _load_settings().get("health_enabled", True):
                data = _page("模块已关闭", "", "", "").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data); return
            data = render_health().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/tunnel":
            if not _load_settings().get("tunnel_enabled_mod", True):
                data = _page("模块已关闭", "", "", "").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data); return
            data = render_tunnel().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/nodes":
            if not _load_settings().get("nodes_enabled", True):
                data = _page("模块已关闭", "", "", "").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers(); self.wfile.write(data); return
            data = render_nodes().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/favs":
            data = render_favs().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/img":
            q = parse_qs(parsed.query)
            u = (q.get("u") or [""])[0]
            r = (q.get("r") or [""])[0]
            data = None
            ctype = "image/jpeg"
            if u.startswith(("http://", "https://")):
                try:
                    req = urllib.request.Request(u, headers={
                        "User-Agent": "Mozilla/5.0 (Macintosh; Intel "
                                      "Mac OS X 10_15_7) "
                                      "AppleWebKit/605.1.15 (KHTML, "
                                      "like Gecko) Version/14.1.2 "
                                      "Safari/605.1.15",
                        "Referer": r or u})
                    with _open_direct(req, timeout=15) as resp:
                        data = resp.read()
                        ctype = (resp.headers.get_content_type()
                                 or ctype)
                except Exception:
                    data = None
            if data:
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
            else:
                self.send_response(502)
                self.end_headers()
            return
        if parsed.path.startswith("/files/"):
            import mimetypes
            rel = unquote(parsed.path[len("/files/"):])
            root = os.path.realpath(reports_root())
            target = os.path.realpath(os.path.join(root, rel))
            if target.startswith(root) and os.path.isfile(target):
                with open(target, "rb") as fh:
                    data = fh.read()
                self.send_response(200)
                self.send_header(
                    "Content-Type",
                    mimetypes.guess_type(target)[0]
                    or "application/octet-stream")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
            else:
                self.send_response(404)
                self.end_headers()
            return
        if parsed.path in ("/kpl", "/kpl.json") and \
                not _load_settings().get("kpl_enabled", True):
            if parsed.path.endswith(".json"):
                data = json.dumps({"error": "disabled"}).encode("utf-8")
                self.send_response(403)
                self.send_header("Content-Type", "application/json")
            else:
                data = _disabled_page("开盘啦数据").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type",
                                 "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/kpl":
            data = render_kpl().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/kpl-plate.json":
            if not _load_settings().get("kpl_enabled", True):
                return self._send(
                    403, "text/plain; charset=utf-8", "开盘啦模块已关闭")
            code = (parse_qs(parsed.query).get("code") or [""])[0]
            if code.isdigit() and len(code) == 6:
                try:
                    base = _KPL_CACHE["data"] or _kpl_data()
                    payload = _kpl_plate_stocks(code, base["day"])
                    for p in base.get("plates") or []:
                        if str(p.get("code")) == code:
                            payload["name"] = p.get("name")
                            break
                except Exception as e:
                    payload = {"error": str(e)}
            else:
                payload = {"error": "bad code"}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/kpl-mood.json":
            if not _load_settings().get("kpl_enabled", True):
                return self._send(
                    403, "text/plain; charset=utf-8", "开盘啦模块已关闭")
            q = parse_qs(parsed.query)
            kind = (q.get("kind") or ["bucket"])[0]
            bk = (q.get("b") or [""])[0]
            try:
                pg = int((q.get("page") or ["1"])[0])
            except ValueError:
                pg = 1
            dayp = (q.get("day") or [""])[0]
            try:
                payload = _kpl_mood_popup(kind, bk, pg, dayp)
            except Exception as e:
                payload = {"error": str(e)}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/kpl-live.json":
            if not _load_settings().get("kpl_enabled", True):
                return self._send(
                    403, "text/plain; charset=utf-8", "开盘啦模块已关闭")
            try:
                fr = _kpl_fragments(_kpl_fast_data())
                d0 = _KPL_FAST_CACHE["data"] or {}
                payload = {"mood": fr["mood"], "idx": fr["idx"],
                           "idxcy": fr["idxcy"], "idxkc": fr["idxkc"],
                           "kospi": fr["kospi"], "t": d0.get("t", "")}
            except Exception as e:
                payload = {"error": str(e)}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/kpl.json":
            if parse_qs(parsed.query).get("fresh"):
                fresh_d = _kpl_fetch_all()
                _KPL_CACHE.update(ts=time.time(), data=fresh_d)
                _kpl_save_seed(fresh_d)
                data = json.dumps(
                    _kpl_fragments(fresh_d)).encode("utf-8")
            else:
                data = json.dumps(
                    _kpl_fragments(_kpl_data())).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/zt", "/top", "/hot", "/art") and (
                (parsed.path == "/zt"
                 and not _load_settings().get("zt_enabled", True))
                or (parsed.path == "/top"
                    and not _load_settings().get("top_enabled", True))
                or (parsed.path == "/hot"
                    and not _load_settings().get("hot_enabled", True))
                or (parsed.path == "/art"
                    and not _load_settings().get("art_enabled", True))):
            data = _disabled_page(
                {"/zt": "涨停复盘", "/top": "排行TOP",
                 "/hot": "股票热榜", "/art": "热门文章"}[parsed.path]
                ).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/art/fetch":
            _art_fetch_all(manual=True)
            srcq = parse_qs(parsed.query).get("src", ["xq"])[0]
            if srcq not in ("xq", "tgb", "jy"):
                srcq = "xq"
            self.send_response(302)
            self.send_header("Location",
                             f"/art?src={srcq}&panel=1&embed=1")
            self.end_headers()
            return
        if parsed.path == "/art":
            srcq = parse_qs(parsed.query).get("src", ["xq"])[0]
            if srcq not in ("xq", "tgb", "jy"):
                srcq = "xq"
            data = render_art(srcq).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/hot":
            q = parse_qs(parsed.query)
            body_b = render_hot(bool(q.get("fresh")),
                                (q.get("src") or ["em"])[0]
                                ).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body_b)))
            self.end_headers()
            self.wfile.write(body_b)
            return
        if parsed.path == "/top":
            body_b = render_top().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body_b)))
            self.end_headers()
            self.wfile.write(body_b)
            return
        if parsed.path == "/zt":
            q = parse_qs(parsed.query)
            day = (q.get("d") or [""])[0]
            if not re.match(r"^\d{4}-\d{2}-\d{2}$", day or ""):
                day = f"{datetime.now(LOCAL_TZ):%Y-%m-%d}"
                for _ in range(5):
                    if _zt_data(day)["zt_n"]:
                        break
                    day = _zt_shift(day, -1)
            body_b = render_zt(day, _zt_data(day)).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type",
                             "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body_b)))
            self.end_headers()
            self.wfile.write(body_b)
            return
        if parsed.path in ("/news", "/news.json") and \
                not _load_settings().get("news_enabled", True):
            if parsed.path.endswith(".json"):
                data = json.dumps({"error": "disabled"}).encode("utf-8")
                self.send_response(403)
                self.send_header("Content-Type", "application/json")
            else:
                data = _disabled_page("东财快讯").encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type",
                                 "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/zsxq":
            q = parse_qs(parsed.query)
            gid = (q.get("g") or [None])[0]
            data = render_zsxq(gid).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/list-stamp":
            data = json.dumps(
                {"stamp": _index_stamp()}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/zsxq/fetch":
            q = parse_qs(parsed.query)
            gid = (q.get("g") or ["all"])[0]
            if gid == "all":
                tot, errs, ok_groups = 0, [], 0
                for g2, _n2 in ZSXQ_GROUPS:
                    try:
                        tot += _zsxq_pull_retry(g2)
                        ok_groups += 1
                    except Exception as e:
                        _zsxq_note_failure(g2, e)
                        errs.append(str(e))
                payload = ({"ok": True, "new": tot} if ok_groups else
                           {"ok": False, "error": "；".join(errs)})
            elif gid not in dict(ZSXQ_GROUPS):
                payload = {"ok": False, "error": "星球参数不对"}
            else:
                try:
                    payload = {"ok": True, "new": _zsxq_pull_retry(gid)}
                except Exception as e:
                    _zsxq_note_failure(gid, e)
                    payload = {"ok": False, "error": str(e)}
            data = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/news":
            data = render_news().replace(
                "</body>", _annot_feed_assets() + "</body>",
                1).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/news.json":
            fresh = bool(parse_qs(parsed.query).get("fresh"))
            nd = _news_data(fresh)
            data = json.dumps({"hot": nd["hot"], "fast": nd["fast"],
                               "ts": nd["ts"]}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/settings/set":
            q = parse_qs(parsed.query)
            s = _load_settings()
            if "mail_auto" in q:
                s["mail_auto"] = q["mail_auto"][0] in ("1", "true", "on")
            if "mail_min" in q:
                try:
                    s["mail_interval_sec"] = max(
                        60, min(3600, int(float(q["mail_min"][0]) * 60)))
                except Exception:
                    pass
            if "kpl_auto" in q:
                s["kpl_auto"] = q["kpl_auto"][0] in ("1", "true", "on")
            if "kpl_sec" in q:
                try:
                    s["kpl_interval_sec"] = max(
                        15, min(1800, int(q["kpl_sec"][0])))
                except Exception:
                    pass
            if "kpl_fast" in q:
                s["kpl_fast_on"] = q["kpl_fast"][0] in ("1", "true", "on")
            if "kpl_fast_sec" in q:
                try:
                    s["kpl_fast_sec"] = max(
                        3, min(300, int(q["kpl_fast_sec"][0])))
                except Exception:
                    pass
            if "news_auto" in q:
                s["news_auto"] = q["news_auto"][0] in ("1", "true", "on")
            if "news_sec" in q:
                try:
                    s["news_interval_sec"] = max(
                        30, min(1800, int(q["news_sec"][0])))
                except Exception:
                    pass
            if "kpl_enabled" in q:
                s["kpl_enabled"] = q["kpl_enabled"][0] in ("1", "true", "on")
            if "news_enabled" in q:
                s["news_enabled"] = q["news_enabled"][0] in ("1", "true", "on")
            if "zt_enabled" in q:
                s["zt_enabled"] = q["zt_enabled"][0] in ("1", "true", "on")
            if "zt_auto" in q:
                s["zt_auto"] = q["zt_auto"][0] in ("1", "true", "on")
            if "zt_sec" in q:
                try:
                    s["zt_interval_sec"] = max(
                        15, min(1800, int(q["zt_sec"][0])))
                except Exception:
                    pass
            if "top_enabled" in q:
                s["top_enabled"] = q["top_enabled"][0] in ("1", "true", "on")
            if "top_auto" in q:
                s["top_auto"] = q["top_auto"][0] in ("1", "true", "on")
            if "top_sec" in q:
                try:
                    s["top_interval_sec"] = max(
                        15, min(1800, int(q["top_sec"][0])))
                except Exception:
                    pass
            if "zsxq_enabled" in q:
                s["zsxq_enabled"] = q["zsxq_enabled"][0] in ("1", "true", "on")
            if "hot_enabled" in q:
                s["hot_enabled"] = q["hot_enabled"][0] in ("1", "true", "on")
            if "art_enabled" in q:
                s["art_enabled"] = q["art_enabled"][0] in ("1", "true", "on")
            for _mk in ("tunnel_enabled_mod", "nodes_enabled",
                        "health_enabled", "browser_enabled", "m1_enabled",
                        "update_enabled"):
                if _mk in q:
                    s[_mk] = q[_mk][0] in ("1", "true", "on")
            if "zsxq_min" in q:
                try:
                    s["zsxq_interval_min"] = max(
                        5, min(240, int(q["zsxq_min"][0])))
                except Exception:
                    pass
            if "zsxq_token" in q:
                s["zsxq_token"] = q["zsxq_token"][0].strip()[:512]
            if "xq_token" in q:
                s["xq_token"] = q["xq_token"][0].strip()[:4096]
            if "tgb_token" in q:
                s["tgb_token"] = q["tgb_token"][0].strip()[:4096]
            if "jy_token" in q:
                s["jy_token"] = q["jy_token"][0].strip()[:4096]
            if "art_min" in q:
                try:
                    s["art_interval_min"] = max(
                        5, min(240, int(q["art_min"][0])))
                except Exception:
                    pass
            _save_settings(s)
            _resp_s = dict(s)
            if _resp_s.get("zsxq_token"):
                _resp_s["zsxq_token"] = "••••"
            if _resp_s.get("xq_token"):
                _resp_s["xq_token"] = "••••"
            if _resp_s.get("tgb_token"):
                _resp_s["tgb_token"] = "••••"
            if _resp_s.get("jy_token"):
                _resp_s["jy_token"] = "••••"
            data = json.dumps({"ok": True,
                               "settings": _resp_s}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/settings":
            # v104bi：设置页密码——本地免密，外网第二道（表单+Cookie，
            # 避免与外网登录 Basic 冲突）
            _spw = (CFG or {}).get("settings_password") or ""
            if _spw and (self.headers.get("CF-Connecting-IP") or
                         "natapp" in (self.headers.get("Host") or "")):
                import hashlib as _hl
                _tok = _hl.sha256(("settings:" + _spw).encode()).hexdigest()
                if ("settings_ok=" + _tok) not in (
                        self.headers.get("Cookie") or ""):
                    _form = ("<div style='max-width:360px;margin:80px auto;"
                             "font-family:sans-serif'><h3>⚙ 设置</h3>"
                             "<form method='POST' action='/settings-unlock'>"
                             "<input type='password' name='pw' "
                             "placeholder='设置密码' autofocus "
                             "style='width:100%;padding:10px 14px;"
                             "border:1px solid #c8d2dd;border-radius:14px'>"
                             "<button style='margin-top:12px;width:100%;"
                             "padding:10px;border:none;border-radius:14px;"
                             "background:#22344d;color:#fff;cursor:pointer'>"
                             "进入设置</button></form></div>")
                    data = _form.encode("utf-8")
                    self.send_response(200)
                    self.send_header("Content-Type",
                                     "text/html; charset=utf-8")
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers(); self.wfile.write(data); return
            data = render_settings().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/weather.json":
            data = json.dumps({"wx": _yanjiao_weather()},
                              ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/home":
            data = render_home().encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/search":
            q = parse_qs(parsed.query).get("q", [""])[0]
            data = render_search(q).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/openurl":
            u = parse_qs(parsed.query).get("u", [""])[0]
            if u.startswith("http://") or u.startswith("https://"):
                try:
                    subprocess.Popen(["open", u])
                    self.send_response(204)
                except Exception:
                    self.send_response(500)
                self.end_headers()
                return
        if parsed.path == "/tiles/order":
            qs = parse_qs(parsed.query)
            keys = [k for k in
                    qs.get("keys", [""])[0].split(",") if k]
            builtins = {"hist", "favs", "kpl", "news", "zt", "top",
                        "settings"}
            cur = load_tiles()
            by_url = {(t.get("url") or ""): t for t in cur}
            new_order, new_tiles = [], []
            for k in keys:
                if k in builtins:
                    if k not in new_order:
                        new_order.append(k)
                elif k.startswith("u:") and k[2:] in by_url:
                    if k not in new_order:
                        new_order.append(k)
                        new_tiles.append(by_url[k[2:]])
            for t in cur:
                if t not in new_tiles:
                    new_tiles.append(t)
                    new_order.append("u:" + (t.get("url") or ""))
            try:
                save_json(_TILE_ORDER_PATH, new_order)
                save_json(_tiles_path(), new_tiles)
            except Exception:
                pass
            data = b'{"ok": true}'
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/tiles/add", "/tiles/del"):
            qs = parse_qs(parsed.query)
            tiles = load_tiles()
            if parsed.path == "/tiles/add":
                name = qs.get("name", [""])[0].strip()[:20]
                url = qs.get("url", [""])[0].strip()
                if name and (url.startswith("http://")
                             or url.startswith("https://")):
                    tiles.append({
                        "name": name, "url": url,
                        "ch": name[:1],
                        "color": _TILE_COLORS[len(tiles)
                                              % len(_TILE_COLORS)]})
                    save_json(_tiles_path(), tiles)
            else:
                try:
                    i = int(qs.get("i", ["-1"])[0])
                except ValueError:
                    i = -1
                if 0 <= i < len(tiles):
                    tiles.pop(i)
                    save_json(_tiles_path(), tiles)
            data = b'{"ok": true}'
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path in ("/wallpaper.jpg", "/ztbg.jpg",
                            "/topbg.jpg", "/listbg.jpg",
                            "/viewbg.jpg"):
            _wfn = {"/wallpaper.jpg": "nav_wallpaper.jpg",
                    "/ztbg.jpg": "zt_wallpaper.jpg",
                    "/topbg.jpg": "top_wallpaper.jpg",
                    "/listbg.jpg": "list_wallpaper.jpg",
                    "/viewbg.jpg": "view_wallpaper.jpg"}[parsed.path]
            try:
                with open(os.path.join(APP_DIR, _wfn),
                          "rb") as fh:
                    data = fh.read()
                self.send_response(200)
                self.send_header("Content-Type", "image/jpeg")
                self.send_header("Cache-Control",
                                 "public, max-age=604800")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
            except OSError:
                self.send_response(404)
                self.end_headers()
            return
        if parsed.path == "/shell":
            data = SHELL_HTML.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/pending-open/set":
            # 动作端点（只许程序/fetch 调用，绝不当导航地址，v53）：
            # 通知 helper 点击通知时先来这里登记待开项，再唤窗。
            qs = parse_qs(parsed.query)
            obj = _pending_open_clean(
                {"f": unquote(qs.get("f", [""])[0]),
                 "u": unquote(qs.get("u", [""])[0])})
            if obj is None:
                self.send_response(400)
            else:
                _pending_open_store(obj)
                self.send_response(204)
            self.end_headers()
            return
        if parsed.path == "/pending-open/take":
            # 壳轮询消费待开项：读到即清、一次性。动作端点，
            # 只 fetch 不导航（v53）。
            data = json.dumps(_pending_open_take() or {}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if parsed.path == "/addmuse":
            # v92：报告页表格右键「添加到 muse 池」：服务端直接把
            # 代码写进东财经典版 SelfStocks_v1.plist 的 muse 组
            # （不再经 Hammerspoon 点界面）。200 回 added/exists
            # 纯文本；代码不合法 404；找不到自选文件 500。
            # v93：&restart=1 且真有新增、东财在运行时，后台发起
            # 自动重启，回 added_restart；其余情形与 v92 相同。
            qs = parse_qs(parsed.query)
            code = qs.get("code", [""])[0]
            name = qs.get("name", [""])[0]
            want_restart = qs.get("restart", [""])[0] == "1"
            if not (len(code) == 6 and code.isdigit()):
                self.send_response(404)
                self.end_headers()
                return
            try:
                r = _muse_add_one(code, name, restart=want_restart)
            except Exception:
                r = None
            if r is None:
                self.send_response(500)
                self.end_headers()
                return
            result, triggered = r
            if result == "added" and triggered:
                result = "added_restart"
            body = result.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/addmuse-batch":
            # v92：整表/整页批量添加：codes 逗号分隔，逐个校验
            # （6 位数字）、去重保序，一次写入（版本号只 +1），
            # 回 JSON {"added","exists","total"}；无有效代码时
            # 直接回全零、不定位文件。
            # v93：&restart=1 同 /addmuse，JSON 多回 "restart"。
            # v94：批量的 &restart=1 改为东财在运行就重启（即使
            # added=0 全已在池）；单只 /addmuse 规则不变。
            qs = parse_qs(parsed.query)
            want_restart = qs.get("restart", [""])[0] == "1"
            codes, seen = [], set()
            for c in qs.get("codes", [""])[0].split(","):
                c = c.strip()
                if len(c) == 6 and c.isdigit() and c not in seen:
                    seen.add(c)
                    codes.append(c)
            if codes:
                try:
                    r = _muse_add_codes([(c, "") for c in codes],
                                        batch=True, restart=want_restart)
                except Exception:
                    r = None
                if r is None:
                    self.send_response(500)
                    self.end_headers()
                    return
                added, exists, triggered = r
                payload = {"added": len(added), "exists": len(exists),
                           "total": len(codes), "restart": triggered}
            else:
                payload = {"added": 0, "exists": 0, "total": 0,
                           "restart": False}
            body = json.dumps(payload).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/addmuse-status":
            # v93：muse 组现只数（右键菜单给「清空 muse 池」标
            # 计数用）。定位不到自选文件 500。
            try:
                count = _muse_status_count()
            except Exception:
                count = None
            if count is None:
                self.send_response(500)
                self.end_headers()
                return
            body = json.dumps({"count": count}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/addmuse-clear":
            # v93：清空 muse 组（右键菜单两步确认后才调）。非空
            # 才落盘（版本号 +1、滚动备份＋原子替换）；回 JSON
            # {"cleared": X}；定位不到自选文件 500。
            try:
                cleared = _muse_clear()
            except Exception:
                cleared = None
            if cleared is None:
                self.send_response(500)
                self.end_headers()
                return
            body = json.dumps({"cleared": cleared}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/addmuse-restart":
            # v94：页面菜单单独「重启东财」：不写自选文件，只把
            # 经典版退出重开。东财没在运行回 {"restarting":
            # false}；在运行则发起后台重启（已有一轮在跑也算
            # 正在重启），回 {"restarting": true}。
            try:
                restarting = _em_restart_only()
            except Exception:
                restarting = False
            body = json.dumps({"restarting": restarting}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/jump":
            code = parse_qs(parsed.query).get("code", [""])[0]
            if code.isdigit() and len(code) == 6:
                if _is_mobile_ua(self):
                    # 手机端：302 到东财个股页，系统唤起东财 App；
                    # 不再触发 Mac 经典版（2026-12-17 用户定）
                    self.send_response(302)
                    self.send_header("Location", _em_quote_url(code))
                    self.end_headers()
                    return
                try:
                    subprocess.Popen(
                        ["open", f"hammerspoon://emjump?code={code}"])
                    self.send_response(204)
                except Exception:
                    self.send_response(500)
                self.end_headers()
                return
        if parsed.path == "/fs":
            try:
                subprocess.Popen(["open", "hammerspoon://togglefs"])
                self.send_response(204)
            except Exception:
                self.send_response(500)
            self.end_headers()
            return
        if parsed.path == "/webhome":
            try:
                subprocess.Popen(["open", "http://127.0.0.1:8765/home"])
                self.send_response(204)
            except Exception:
                self.send_response(500)
            self.end_headers()
            return
        if parsed.path == "/quit":
            data = "已退出".encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

            def _quit():
                # 先卸掉 launchd 自启，否则 KeepAlive 会立刻把进程拉回来
                plist = os.path.expanduser(
                    "~/Library/LaunchAgents/com.muse.mailreports.plist")
                try:
                    subprocess.run(["launchctl", "unload", plist],
                                   timeout=10)
                except Exception:
                    pass
                os._exit(0)

            threading.Timer(0.6, _quit).start()
            return
        if parsed.path == "/popout":
            rel = unquote(parse_qs(parsed.query).get("f", [""])[0])
            root = os.path.realpath(reports_root())
            target = os.path.realpath(os.path.join(root, rel))
            if target.startswith(root) and os.path.isfile(target) \
                    and target.endswith(".html"):
                url = ("http://127.0.0.1:8765/view?f="
                       + quote(rel, safe=""))
                try:
                    subprocess.Popen(["open", url])
                    self.send_response(204)
                except Exception:
                    self.send_response(500)
                self.end_headers()
                return
        if parsed.path == "/reveal":
            rel = unquote(parse_qs(parsed.query).get("f", [""])[0])
            root = os.path.realpath(reports_root())
            target = os.path.realpath(os.path.join(root, rel))
            if target.startswith(root) and os.path.isfile(target):
                try:
                    subprocess.run(["open", "-R", target], timeout=10)
                    self.send_response(204)
                except Exception:
                    self.send_response(500)
                self.end_headers()
                return
        if parsed.path == "/srclink":
            # 报告正文里的来源链接是相对 .md 文件名（如记账/回测表的
            # 「首次提及场次」链接）：找来源报告 302 到它的 /view；
            # 找不到回提示页，绝不让 iframe 冲空白页。
            # v78：存盘名带 HHMM_ 前缀、主题又被 sanitize 过（空格与
            # 中点变 -、9:35 写成 9-35），与 .md 文件干对不上，匹配
            # 细节见 _srclink_match（归一化＋分层匹配，hint 兜底）。
            name = parse_qs(parsed.query).get("name", [""])[0].strip()
            hint = parse_qs(parsed.query).get("hint", [""])[0].strip()
            name = os.path.basename(name)
            if name.lower().endswith(".md"):
                name = name[:-3]
            target_rel = _srclink_match(name, hint) if name else ""
            if target_rel:
                self.send_response(302)
                self.send_header(
                    "Location",
                    "/view?f=" + quote(target_rel, safe="")
                    + "&panel=1&embed=1")
                self.end_headers()
            else:
                page = ('<!DOCTYPE html><html><head>'
                        '<meta charset="utf-8">'
                        '<title>未找到来源报告</title></head>'
                        '<body style="font-family:sans-serif;'
                        'background:#0a1220;color:#e5edf7;'
                        'text-align:center;padding:80px 20px">'
                        '<div style="font-size:44px">🔍</div>'
                        '<p style="font-size:19px">'
                        '未找到来源报告（可能已被删除）</p>'
                        '</body></html>').encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type",
                                 "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(page)))
                self.end_headers()
                self.wfile.write(page)
            return
        if parsed.path == "/view":
            rel = unquote(parse_qs(parsed.query).get("f", [""])[0])
            panel = parse_qs(parsed.query).get("panel", [""])[0] == "1"
            embed = parse_qs(parsed.query).get("embed", [""])[0] == "1"
            bare = parse_qs(parsed.query).get("bare", [""])[0] == "1"
            root = os.path.realpath(reports_root())
            target = os.path.realpath(os.path.join(root, rel))
            if target.startswith(root) and os.path.isfile(target) \
                    and target.endswith(".html"):
                subj = ""
                fullrel = ""
                yzstat = ""
                with LOCK:
                    for e in load_manifest():
                        if rel in (e.get("full"), e.get("body")):
                            subj = _esc(e["subject"])
                            if e.get("fav") == "纪律":
                                yzstat = _discipline_status_text(e)
                            if rel == e.get("body") and e.get("full") \
                                    and e.get("src") != "zsxq":
                                fullrel = e["full"]
                            break
                # 服务内看报告时顶部加一条导航：回索引＋邮件标题＋全屏按钮，
                # 并放宽版心（磁盘上的原文件不动）
                if panel and embed:
                    index_href = "/report?panel=1&embed=1"
                elif panel:
                    index_href = "/report?panel=1"
                else:
                    index_href = "/report"
                webbtn = ""
                if fullrel:
                    fq = quote(fullrel, safe="")
                    extra = "&panel=1" if panel else ""
                    extra += "&embed=1" if embed else ""
                    webbtn += (
                        f'<a href="/view?f={fq}{extra}" '
                        'style="color:#7c2d12;font-weight:bold;flex:none;'
                        'text-decoration:none;font-size:15px;'
                        'display:inline-block;'
                        'background:#fbbf24;'
                        'padding:8px 18px;border-radius:20px;">'
                        '📄 看完整版</a>')
                    subj += "（正文简要）"
                fs_margin = ""
                if panel:
                    webbtn = ('<a href="javascript:void(0)" '
                              'onclick="fetch(\'/webhome\')" '
                              'style="color:#1f3a5f;font-weight:bold;flex:none;'
                              'text-decoration:none;font-size:15px;'
                              'display:inline-block;'
                              'background:#fff;'
                              'padding:8px 18px;border-radius:20px;">'
                              '🌐 网页版主页</a>')
                nav = ('<div style="position:sticky;top:0;z-index:999;'
                       'background:#1f3a5f;padding:12px 20px;display:flex;'
                       'align-items:center;gap:16px;">'
                       f'<a href="{index_href}" style="color:#fff;'
                       'font-weight:bold;'
                       'text-decoration:none;font-size:18px;'
                       'display:inline-block;flex:none;'
                       'background:rgba(255,255,255,.16);'
                       'padding:8px 18px;border-radius:8px;">← 报告索引</a>'
                       f'<span style="color:#fff;font-size:17px;flex:1;'
                       f'text-align:center;'
                       f'font-weight:bold;">{subj}</span>'
                       + webbtn +
                       f'<a href="javascript:void(0)" onclick="toggleFS()" '
                       f'style="color:#fff;font-weight:bold;flex:none;'
                       f'text-decoration:none;font-size:16px;'
                       f'{fs_margin}display:inline-block;'
                       f'background:rgba(255,255,255,.16);'
                       f'padding:8px 16px;border-radius:8px;">⛶ 全屏</a>'
                       '</div>'
                       # v104：左下角返回按钮（2026-12-15 用户定）
                       f'<a href="{index_href}" style="position:fixed;'
                       'left:22px;bottom:22px;z-index:999;'
                       'color:#fff;font-weight:bold;'
                       'text-decoration:none;font-size:16px;'
                       'background:rgba(31,58,95,.92);'
                       'width:52px;height:52px;line-height:52px;'
                       'text-align:center;font-size:22px;'
                       'border-radius:50%;'
                       'box-shadow:0 6px 18px rgba(0,0,0,.35);" '
                       'title="返回报告索引">←</a>'
                       '<script>var fsTried=false;'
                       'function toggleFS(){'
                       'if(document.fullscreenElement){'
                       'document.exitFullscreen();return}'
                       'function fb(){if(!fsTried){fsTried=true;'
                       'fetch("/fs")}}'
                       'try{'
                       'var r=document.documentElement.requestFullscreen();'
                       'if(r&&r.catch){r.catch(fb)}'
                       'setTimeout(function(){'
                       'if(!document.fullscreenElement)fb()},700);'
                       '}catch(e){fb()}}'
                       'function emQuoteUrl(c){c=String(c);'
                       'var p=c.indexOf("920")===0?"bj":'
                       '/^[69]/.test(c)?"sh":/^[48]/.test(c)?"bj":"sz";'
                       'return "https://quote.eastmoney.com/"+p+c+'
                       '".html"}'
                       'function jumpStock(c){'
                       'if(/Android|iPhone|iPad|iPod/i.test('
                       'navigator.userAgent)){'
                       'location.href=emQuoteUrl(c);return}'
                       'fetch("/jump?code=" + c)}'
                       '</script>'
                       '<style>body{background:#0a1220 '
                       'url(\'/viewbg.jpg\') center/cover fixed '
                       'no-repeat !important}'
                       '.reportcard{max-width:1600px;margin:16px auto;'
                       'background:rgba(255,255,255,.97);'
                       'border-radius:12px;padding:10px 24px 22px;'
                       'box-shadow:0 6px 28px rgba(0,0,0,.4)}'
                       'div[style*="max-width"]'
                       '{max-width:1760px !important;'
                       'background:rgba(255,255,255,.97);'
                       'border-radius:12px;margin-top:16px;'
                       'margin-bottom:16px;'
                       'box-shadow:0 6px 28px rgba(0,0,0,.4)}</style>'
                       ).encode("utf-8")
                with open(target, "rb") as fh:
                    raw = fh.read()
                if _is_mobile_ua(self):
                    # 手机端看报告：股票名链接直接换成东财个股页，
                    # 点开唤起东财 App（2026-12-17 用户定）；电脑端
                    # 不受影响，照旧 hammerspoon 跳经典版
                    raw = re.sub(
                        rb'href="hammerspoon://emjump\?code=(\d{6})"',
                        lambda m: b'href="' + _em_quote_url(
                            m.group(1).decode()).encode() + b'"', raw)
                if panel or bare:
                    # 面板内点股票名不走 webview 的协议交接（会卡），改走
                    # 本地服务 /jump 用系统方式打开，和浏览器里点一致
                    raw = re.sub(
                        rb'href="hammerspoon://emjump\?code=(\d+)"',
                        lambda m: b"href='javascript:jumpStock(\""
                                  + m.group(1) + b"\")'", raw)
                # 报告文件结构不一（有的没有 max-width 容器、甚至没有
                # <body>），统一在服务端套一层自有白卡容器，保证正文
                # 永远落在近实心白卡上、不透出背景图
                if not bare:
                    mb = re.search(rb"<body[^>]*>", raw, re.I)
                    if mb:
                        raw = (raw[:mb.end()]
                               + b'<div class="reportcard">'
                               + raw[mb.end():])
                        j = raw.lower().rfind(b"</body>")
                        raw = (raw[:j] + b"</div>" + raw[j:]) \
                            if j > 0 else raw + b"</div>"
                    else:
                        raw = (b'<div class="reportcard">' + raw
                               + b"</div>")
                if bare:
                    # 弹窗内嵌模式：不套导航与白卡，只给股票链接换上
                    # fetch 跳转（星球帖弹窗用，保留帖子原底色）
                    data = (b'<script>function emQuoteUrl(c){'
                            b'c=String(c);var p=c.indexOf("920")===0?'
                            b'"bj":/^[69]/.test(c)?"sh":'
                            b'/^[48]/.test(c)?"bj":"sz";'
                            b'return "https://quote.eastmoney.com/"'
                            b'+p+c+".html"}'
                            b'function jumpStock(c){'
                            b'if(/Android|iPhone|iPad|iPod/i.test('
                            b'navigator.userAgent)){'
                            b'location.href=emQuoteUrl(c);return}'
                            b'fetch("/jump?code=" + c)}</script>' + raw)
                else:
                    if yzstat:
                        nav += ('<div style="background:#fdf6e3;'
                                'color:#7a6a2f;font-size:13px;'
                                'padding:6px 20px">📮 纪律线推送：'
                                f'{_esc(yzstat)}</div>').encode("utf-8")
                    data = nav + raw
                # 补齐整行点击＋悬停（旧文件/正文版没带这段脚本时靠它；
                # 已自带脚本的行有 data-jump 标记、自动跳过不重复绑）
                shim = ('<style>.rptscroll{overflow-x:auto;'
                        'max-width:100%}'
                        'tbody tr:hover{filter:brightness(1.15)}'
                        'tbody tr:hover td{background-color:'
                        'rgba(255,183,28,.38)!important}'
                        'tbody tr:hover td:first-child{'
                        'box-shadow:inset 5px 0 0 #f59e0b}'
                        'tbody tr[data-jump]{cursor:pointer}</style>'
                        '<script>document.querySelectorAll('
                        '".reportcard table")'
                        '.forEach(function(tb){'
                        'var w=document.createElement("div");'
                        'w.className="rptscroll";'
                        'tb.parentNode.insertBefore(w,tb);'
                        'w.appendChild(tb);});'
                        'document.querySelectorAll("tbody tr")'
                        '.forEach(function(tr){'
                        'if(tr.getAttribute("data-jump"))return;'
                        'var link=tr.querySelector('
                        '\'a[href^="hammerspoon://"],'
                        'a[href^="javascript:jumpStock"]\');'
                        'if(!link)return;'
                        'tr.setAttribute("data-jump","1");'
                        'tr.addEventListener("click",function(e){'
                        'if(e.target.closest("a"))return;'
                        'if(e.target.closest(".rsn"))return;'
                        'link.click();});});</script>'
                        '<script>document.addEventListener("click",'
                        'function(e){'
                        'var a=(e.target&&e.target.closest)?'
                        'e.target.closest("a"):null;'
                        'if(!a)return;'
                        'var h=a.getAttribute("href");'
                        'if(!h)return;'
                        'if(h.indexOf("://")>0)return;'
                        'if(h.charAt(0)==="#")return;'
                        'if(h.toLowerCase().indexOf("javascript:")==0)'
                        'return;'
                        'var p=h.split(/[?#]/)[0];'
                        'if(p.length<4||p.slice(-3).toLowerCase()!='
                        '".md")return;'
                        'e.preventDefault();'
                        'var base=p.split("/").pop();'
                        'try{base=decodeURIComponent(base);}catch(err){}'
                        'var stem=base.slice(0,base.length-3);'
                        'if(!stem)return;'
                        'var title=(a.textContent||"").trim()||stem;'
                        'var hint="";'
                        'var cell=a.closest?a.closest("td,th"):null;'
                        'if(cell){hint=(cell.textContent||"")'
                        '.trim().slice(0,80);}'
                        'var url="/srclink?name="+'
                        'encodeURIComponent(stem)+(hint?'
                        '"&hint="+encodeURIComponent(hint):"");'
                        'var inShell=/[?&]embed=1/.test(location.search);'
                        'fetch(url).then(function(r){'
                        'var fu=r.url||url;'
                        'if(inShell){'
                        'var m=/[?&]f=([^&]*)/.exec(fu);'
                        'if(m){parent.postMessage({museTab:'
                        'decodeURIComponent(m[1]),museTitle:title},'
                        '"*");return;}}'
                        'window.open(fu,"_blank");'
                        '}).catch(function(){'
                        'window.open(url,"_blank");});'
                        '});</script>'
                        '<script>/* v81 .rsn 弹窗兜底：大体积全版邮件发送前'
                        '剥掉了转换器的弹窗脚本，存进来的文件只有 👁 标记'
                        '没有脚本——由本段补上同款弹窗（点 👁 弹浮层看全文）。'
                        '文件若自带转换器弹窗脚本（脚本正文含 rsn-pop 字样）'
                        '则不重复绑，避免双弹窗。 */'
                        '(function(){'
                        'var ss=document.scripts,hasNative=false;'
                        'for(var i=0;i<ss.length;i++){'
                        'if(ss[i]===document.currentScript)continue;'
                        'var tx=ss[i].textContent||"";'
                        'if(tx.indexOf("rsn-pop")>=0){'
                        'hasNative=true;break;}}'
                        'if(hasNative)return;'
                        'var pop=null,curEye=null;'
                        'function hidePop(){'
                        'if(pop)pop.style.display="none";curEye=null;}'
                        'function ensurePop(){'
                        'if(pop)return pop;'
                        'pop=document.createElement("div");'
                        'pop.className="rsn rsn-pop";'
                        'pop.setAttribute("style","position:fixed;'
                        'display:none;background:#fff;'
                        'border:1px solid #d9d9d9;border-radius:10px;'
                        'box-shadow:0 8px 30px rgba(0,0,0,.28);'
                        'padding:14px 16px;max-width:480px;'
                        'max-height:60vh;overflow:auto;z-index:99999;'
                        'font-size:17px;line-height:1.75;color:#222;'
                        'word-break:break-word;");'
                        'document.body.appendChild(pop);'
                        'return pop;}'
                        'document.addEventListener("click",function(e){'
                        'var eye=(e.target&&e.target.closest)?'
                        'e.target.closest(".rsn-eye"):null;'
                        'if(eye){'
                        'e.stopPropagation();'
                        'if(curEye===eye&&pop&&'
                        'pop.style.display!=="none"){hidePop();return;}'
                        'var store=eye.parentNode?'
                        'eye.parentNode.querySelector(".rsn-store"):null;'
                        'if(!store)return;'
                        'var p=ensurePop();'
                        'p.innerHTML=store.innerHTML;'
                        'p.style.display="block";'
                        'var vw=window.innerWidth||'
                        'document.documentElement.clientWidth;'
                        'var vh=window.innerHeight||'
                        'document.documentElement.clientHeight;'
                        'var x=e.clientX+14,y=e.clientY+14;'
                        'if(x+492>vw)x=Math.max(8,vw-492);'
                        'p.style.left=x+"px";p.style.top=y+"px";'
                        'var h=p.offsetHeight;'
                        'if(y+h>vh-8)'
                        'p.style.top=Math.max(8,vh-h-8)+"px";'
                        'curEye=eye;'
                        'return;}'
                        'if(pop&&pop.style.display!=="none"){'
                        'if(e.target&&e.target.closest&&'
                        'e.target.closest(".rsn-pop")){'
                        'e.stopPropagation();'
                        'if(e.target.closest("a"))hidePop();'
                        'return;}'
                        'hidePop();}'
                        '},true);'
                        'document.addEventListener("keydown",function(e){'
                        'if(e.key==="Escape"||e.keyCode===27)hidePop();'
                        '});'
                        '})();</script>'
                        '<style>th[data-sortable]{cursor:pointer}'
                        'th[data-sortable]:hover{background:#dbe7f7}</style>'
                        '<script>/* v83 表头排序兜底：全版直发发送前剥掉了'
                        '转换器的排序脚本，存进来的文件点表头没反应——'
                        '由本段补上（点一次升序、再点降序；数值感知：'
                        '带符号百分比/数字取数值，涨幅（现价）类混合文本'
                        '取首个数值，金额认万/亿，纯文本按中文序，'
                        '空值永远垫底）。文件若自带转换器排序脚本'
                        '（脚本正文含 __sortBy 字样）则不重复绑。 */'
                        '(function(){'
                        'var ss=document.scripts,hasNative=false;'
                        'for(var i=0;i<ss.length;i++){'
                        'if(ss[i]===document.currentScript)continue;'
                        'var tx=ss[i].textContent||"";'
                        'if(tx.indexOf("__sortBy")>=0){'
                        'hasNative=true;break;}}'
                        'if(hasNative)return;'
                        'function cellVal(td){'
                        'if(!td)return null;'
                        'var t=(td.textContent||"").replace(/,/g,"");'
                        'while(t.length&&t.charCodeAt(0)<=32)'
                        't=t.slice(1);'
                        'while(t.length&&'
                        't.charCodeAt(t.length-1)<=32)'
                        't=t.slice(0,t.length-1);'
                        'if(t===""||t==="—"||t==="-"||t==="未核")'
                        'return null;'
                        'var m=t.match(/[+-]?[0-9]+(?:\\.[0-9]+)?/);'
                        'if(!m)return t;'
                        'var v=parseFloat(m[0]);'
                        'var rest=t.slice(m.index+m[0].length);'
                        'if(rest.charAt(0)==="亿")v=v*100000000;'
                        'else if(rest.charAt(0)==="万")v=v*10000;'
                        'return v;}'
                        'function sortBy(tb,idx,dir){'
                        'var body=tb.querySelector("tbody");'
                        'if(!body)return;'
                        'var rows=Array.prototype.slice.call('
                        'body.querySelectorAll("tr"));'
                        'rows.sort(function(a,b){'
                        'var va=cellVal(a.children[idx]),'
                        'vb=cellVal(b.children[idx]);'
                        'if(va===null||vb===null){'
                        'if(va===null&&vb===null)return 0;'
                        'return va===null?1:-1;}'
                        'var c;'
                        'if(typeof va==="number"&&'
                        'typeof vb==="number")c=va-vb;'
                        'else c=String(va).localeCompare('
                        'String(vb),"zh");'
                        'return dir==="desc"?-c:c;});'
                        'for(var i=0;i<rows.length;i++)'
                        'body.appendChild(rows[i]);}'
                        'document.querySelectorAll("table")'
                        '.forEach(function(tb){'
                        'var thead=tb.querySelector("thead");'
                        'if(!thead)return;'
                        'var trs=thead.querySelectorAll("tr");'
                        'if(!trs.length)return;'
                        'var ths=trs[trs.length-1]'
                        '.querySelectorAll("th");'
                        'if(!ths.length)return;'
                        'Array.prototype.forEach.call(ths,'
                        'function(th,i){'
                        'th.setAttribute("data-sortable","1");'
                        'th.title="点击按此列排序";'
                        'th.addEventListener("click",function(){'
                        'var dir=th.getAttribute("data-dir")==="asc"'
                        '?"desc":"asc";'
                        'Array.prototype.forEach.call(ths,'
                        'function(x){'
                        'x.removeAttribute("data-dir");'
                        'x.textContent=x.textContent'
                        '.replace(/ [▲▼]$/,"");});'
                        'th.setAttribute("data-dir",dir);'
                        'th.textContent=th.textContent+" "+'
                        '(dir==="asc"?"▲":"▼");'
                        'sortBy(tb,i,dir);});'
                        '});'
                        '});'
                        '})();</script>'
                        ).encode("utf-8")
                data += shim
                data += _musepool_inject(rel)
                data += _findbar_inject(rel)
                data += _annot_doc_inject(rel)
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
                return
        self.send_response(404)
        self.end_headers()




_TUNNEL_URL_PATH = os.path.join(APP_DIR, "tunnel-url.txt")
_TUNNEL_PROC = [None]
_TUNNEL_LOG = os.path.join(APP_DIR, "tunnel.log")


def _read_url_file(name):
    try:
        with open(os.path.join(APP_DIR, name), encoding="utf-8") as fh:
            return fh.read().strip()
    except OSError:
        return ""


def _access_info_text(changed_url=""):
    """v108：地址变更邮件正文——双隧道＋内网＋密码设置一封写全。"""
    cf = _read_url_file("tunnel-url.txt")
    na = _read_url_file("natapp-url.txt")
    if not na:
        try:
            with open(os.path.join(APP_DIR, "natapp.log"),
                      encoding="utf-8", errors="replace") as fh:
                _m = re.findall(r"https?://[a-z0-9]+\.natappfree\.cc",
                                fh.read())
                na = _m[-1] if _m else ""
        except OSError:
            pass
    if changed_url and "natapp" in changed_url:
        na = changed_url
    elif changed_url:
        cf = changed_url
    lan = ""
    try:
        import socket as _sock
        _s = _sock.socket(_sock.AF_INET, _sock.SOCK_DGRAM)
        _s.connect(("8.8.8.8", 80))
        lan = _s.getsockname()[0]
        _s.close()
    except Exception:
        pass
    def pw(key):
        v = (CFG or {}).get(key) or ""
        return v if v else "未设置（免密）"
    lines = [
        "报告服务访问信息（地址有变化时发一封全的）：",
        "",
        f"外网地址1（Cloudflare）：{cf or '未起来'}",
        f"外网地址2（natapp）：{na or '未起来'}",
        f"内网地址（家里WiFi）：http://{lan}:8765" if lan else "内网地址：未取到",
        "本机地址：http://127.0.0.1:8765",
        "",
        "密码设置：",
        f"- 内网/本机：免密",
        f"- 外网登录：{pw('web_password')}（用户名任意，只填密码）",
        f"- natapp 访问：用户名 root / 密码 root（先过这道，再进报告服务）",
        f"- 设置页（外网进设置时）：{pw('settings_password')}",
        f"- 浏览器页（外网打开时）：{pw('browser_password')}",
        "",
        "手机/Windows 客户端填外网地址1或2，家里填内网地址。",
    ]
    return "\n".join(lines)


def _tunnel_notify(url):
    """隧道地址变化：Mac 通知＋邮件发到他自己 163（双地址全量）。"""
    try:
        subprocess.run(["osascript", "-e",
                        f'display notification "{url}" '
                        f'with title "报告服务外网地址"'],
                       capture_output=True, timeout=10)
    except Exception:
        pass
    try:
        msg = EmailMessage()
        msg["From"] = CFG.get("email", "")
        msg["To"] = CFG.get("email", "")
        msg["Subject"] = "报告服务外网地址更新（双地址＋密码）"
        msg.set_content(_access_info_text(url))
        with smtplib.SMTP_SSL("smtp.163.com", 465, timeout=30) as srv:
            srv.login(CFG.get("email", ""), CFG.get("auth_code", ""))
            srv.send_message(msg)
    except Exception as exc:
        log(f"隧道地址邮件通知失败：{exc}")


def _natapp_loop():
    """v104bm（2026-12-16 用户定）：natapp 第二隧道，与 CF 并存。
    config natapp_token 有值且 natapp 客户端存在时拉起。"""
    import subprocess as _sp
    while True:
        try:
            token = (CFG or {}).get("natapp_token") or ""
            exe = os.path.join(APP_DIR, "natapp")
            if token and os.path.exists(exe):
                logf = open(os.path.join(APP_DIR, "natapp.log"), "ab")
                proc = _sp.Popen([exe, "-authtoken=" + token, "-log=stdout"],
                                 stdout=logf, stderr=logf)
                for _ in range(20):
                    time.sleep(3)
                    try:
                        with open(os.path.join(APP_DIR, "natapp.log"),
                                  encoding="utf-8",
                                  errors="replace") as fh:
                            _m = re.findall(
                                r"https?://[a-z0-9]+\.natappfree\.cc",
                                fh.read())
                        if _m:
                            _u = _m[-1]
                            _old = ""
                            try:
                                with open(os.path.join(
                                        APP_DIR, "natapp-url.txt"),
                                        encoding="utf-8") as fh:
                                    _old = fh.read().strip()
                            except OSError:
                                pass
                            if _u != _old:
                                with open(os.path.join(
                                        APP_DIR, "natapp-url.txt"),
                                        "w", encoding="utf-8") as fh:
                                    fh.write(_u)
                                _tunnel_notify(_u)
                            break
                    except OSError:
                        pass
                proc.wait()
            time.sleep(30)
        except Exception:
            time.sleep(30)


def _tunnel_loop():
    """v104am（2026-12-16 用户定）：cloudflared 独立进程，
    报告服务重启不连带重启隧道、地址不变。pid 落盘，
    启动时发现旧隧道还活着就接管监控，不新起。"""
    if (CFG or {}).get("tunnel_enabled") is False:
        return
    exe = "/usr/local/bin/cloudflared"
    if not os.path.isfile(exe):
        return
    pid_path = os.path.join(APP_DIR, "tunnel.pid")
    while True:
        # 接管还活着的旧隧道
        try:
            with open(pid_path, encoding="utf-8") as fh:
                old_pid = int(fh.read().strip())
            os.kill(old_pid, 0)
            _TUNNEL_PROC[0] = _PidProc(old_pid)
            while True:
                time.sleep(30)
                os.kill(old_pid, 0)
        except Exception:
            pass
        try:
            logfh = open(_TUNNEL_LOG, "a", encoding="utf-8")
            proc = subprocess.Popen(
                [exe, "tunnel", "--url", "http://localhost:8765"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, start_new_session=True)
            _TUNNEL_PROC[0] = proc
            with open(pid_path, "w", encoding="utf-8") as fh:
                fh.write(str(proc.pid))
            for line in proc.stdout:
                logfh.write(line); logfh.flush()
                m = re.search(r"https://[a-z0-9-]+\.trycloudflare\.com",
                              line)
                if m:
                    url = m.group(0)
                    old = ""
                    try:
                        with open(_TUNNEL_URL_PATH, encoding="utf-8") as fh:
                            old = fh.read().strip()
                    except OSError:
                        pass
                    if url != old:
                        with open(_TUNNEL_URL_PATH, "w",
                                  encoding="utf-8") as fh:
                            fh.write(url)
                        log(f"外网隧道地址：{url}")
                        _tunnel_notify(url)
            proc.wait()
            logfh.close()
        except Exception as exc:
            log(f"隧道进程异常：{exc}")
        time.sleep(10)


class _PidProc:
    """接管旧隧道时的进程句柄替身，只支持 terminate。"""
    def __init__(self, pid):
        self.pid = pid

    def terminate(self):
        os.kill(self.pid, 15)

def main():
    global CFG
    cfg = load_json(CONFIG_PATH, None)
    if not cfg:
        print(f"缺少配置文件 {CONFIG_PATH}，先运行安装脚本。")
        return 1
    CFG = cfg
    os.makedirs(reports_root(), exist_ok=True)
    try:
        _ust = _update_state()
        if _ust.get("status") == "restarting" \
                and int(_ust.get("version") or 0) == VERSION:
            _ust["status"] = "done"
            _save_update_state(_ust)
            log(f"半自动更新完成，当前 v{VERSION}")
    except Exception:
        pass
    t = threading.Thread(target=fetcher_loop, daemon=True)
    t.start()
    t2 = threading.Thread(target=zsxq_loop, daemon=True)
    t2.start()
    t3 = threading.Thread(target=art_loop, daemon=True)
    t3.start()
    threading.Thread(target=_muse_guard_loop, daemon=True).start()
    threading.Thread(target=_m1_guard_loop, daemon=True).start()
    threading.Thread(target=_tunnel_loop, daemon=True).start()
    threading.Thread(target=_natapp_loop, daemon=True).start()
    def _v108_once():
        # v108 上线补发一封全量访问信息，之后只在地址变化时发
        try:
            marker = os.path.join(APP_DIR, "access-info-v108-sent.txt")
            if os.path.exists(marker):
                return
            time.sleep(20)
            _tunnel_notify(_read_url_file("tunnel-url.txt")
                           or _read_url_file("natapp-url.txt"))
            with open(marker, "w", encoding="utf-8") as fh:
                fh.write("sent")
        except Exception:
            pass
    threading.Thread(target=_v108_once, daemon=True).start()
    discipline_push_kick()
    zsxq_push_kick()
    server = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)  # v98: 同时监听局域网
    log(f"服务已启动 http://127.0.0.1:{PORT}（每 {CFG.get('interval_sec', 300)} 秒拉一次）")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
