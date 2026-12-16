# 工具清单与部署说明

本服务用到的外部工具与它们各自的角色。全部为可选增强，
核心报告浏览只依赖 Python 标准库。

| 工具 | 角色 | 必需 |
| --- | --- | --- |
| Python 3（系统自带） | 运行单文件服务 `app.py`，零第三方依赖 | 是 |
| launchd | macOS 托管服务：开机自启、崩溃拉起 | 推荐 |
| Hammerspoon | 窗口壳（菜单栏/标签页窗口）+ 股票链接跳看盘软件 | 可选 |
| 东方财富经典版 | 看盘软件；自选分组本地文件 + 云端镜像目标 | 可选 |
| cloudflared | Cloudflare Tunnel 外网访问 | 可选 |
| natapp | 第二条外网隧道（与 CF 并存） | 可选 |
| Chrome | 登录态来源：自动读取 Cookie/令牌 | 可选 |
| Go + WebView2 | Windows 客户端构建与运行 | 可选 |
| Android APK 壳 | 手机客户端（WebView 套壳） | 可选 |

## Hammerspoon

- 安装：https://www.hammerspoon.org
- 窗口壳：`hammerspoon/muse-reports.lua` 复制到 `~/.hammerspoon/`，
  在 `~/.hammerspoon/init.lua` 末尾加 `pcall(require, "muse-reports")`
- 跳东财经典版：`hammerspoon/init.example.lua` 是脱敏示例，
  绑定 `hammerspoon://emjump?code=688322` 链接——报告里点股票名，
  服务端 `/jump` 中转触发，Hammerspoon 拉起东方财富经典版并
  输入代码跳转。注意 `/jump` 是「只执行、返回 204」的动作地址，
  前端一律用 fetch 触发，绝不能让 iframe 真导航过去。
- 改 init.lua 前先备份；新版本换文件名交付，避免同名缓存。

## 东方财富经典版

- 自选分组本地文件在
  `~/Library/Containers/com.eastmoney.iphone/Data/Library/Application Support/.../SelfStocks_v1.plist`
  （以本机实际路径为准），经典版退出时会回写该文件，所以服务
  有守护线程在交易时段定期把当日累计名单写回。
- 本地写 plist 不同步云端/手机。云同步走网页版自选同一套接口
  `https://myfavor.eastmoney.com/v4/webouter/`（appkey 为网页版
  公开常量），把当日累计名单镜像到云端分组：缺的补、多的删。
- 因此 muse/m2 两个分组是只读池：手动删的会被补回、手动加的
  不在当日名单里会被删。想长期保留的股票放其他分组。

## cloudflared（外网隧道）

- 服务自己后台拉起快速隧道：
  `cloudflared tunnel --url http://localhost:8765`
- 版本注意：新版 cloudflared 需要较新 macOS；macOS 11.5.1
  实测用 **2023.10.0** 版可用（新版会因缺系统符号崩溃）。
  从 GitHub releases 下载对应版本，放到 `/usr/local/bin/cloudflared`，
  若被 Gatekeeper 拦：`sudo xattr -d com.apple.quarantine /usr/local/bin/cloudflared`
- 隧道是独立进程：报告服务重启不连带重启隧道、地址不变；
  只有点页面「重启隧道」或隧道自己挂了才换新地址，
  换地址会弹通知 + 邮件通知并更新外网地址页。
- 免费快速隧道地址每次重启会变；要固定地址需绑自有域名做
  named tunnel，或换国内服务器。
- 外网登录密码在外网地址页设置（有密码/免密二选一）；
  局域网始终免密。经隧道的请求源 IP 是本机，靠
  `CF-Connecting-IP` 头识别为外网并要求密码。

## Chrome Cookie / 令牌自动读取

原理：Chrome 把 Cookie 存在
`~/Library/Application Support/Google/Chrome/Default/Cookies`（SQLite），
值用钥匙串里「Chrome Safe Storage」密钥 AES-128-CBC 加密
（PBKDF2-HMAC-SHA1、salt 为 `saltysalt`、1003 轮、IV 为 16 个空格；
新版明文前 32 字节是域名 SHA256 前缀，需剥掉）。
服务用系统 `security` 命令取密钥、`openssl` 解密，不装第三方库。
首次读取 macOS 会弹钥匙串授权框，点「始终允许」后不再弹。

用途：东方财富云同步 Cookie、知识星球令牌（Cookie +
Local Storage 双路）、雪球/淘股吧/韭研公社 Cookie 自动刷新。
读到的值只存本机 settings/config，绝不入仓、不外发。

## Windows / Android 客户端

- Windows：`windows-client/`，Go + WebView2，构建说明见该目录 README。
- Android：WebView 套壳 APK，首次填服务地址；外网地址页提供下载。
- 客户端只是壳，功能都在服务端，服务端更新客户端不用更新。

## natapp（第二隧道）

- 与 Cloudflare 快速隧道并存，任一可用即可外网访问；服务自动
  拉起、失败重试，地址变化通知 + 邮件。
- Token 在设置页「外网与工具模块」卡里填改，只存本机
  `config.json`，绝不入仓；隧道访问密码在 natapp 侧设置。
- 外网地址页两条地址并列，各带复制与浏览器打开；健康页有
  natapp 状态行。
