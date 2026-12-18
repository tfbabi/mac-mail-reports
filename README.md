# Mac Mail Reports · 本地邮件报告服务

一个跑在你自己 Mac 上的小型本地服务：自动从邮箱（IMAP）拉取指定发件人的
HTML 报告邮件，按日期存到本地，并提供一个只在本机访问的网页界面来
浏览、检索、收藏这些报告；附带开盘啦市场数据页与东方财富 7×24 快讯页。

> **上游系统**：这些报告由
> [ashare-report-system](https://github.com/tfbabi/ashare-report-system)
> （A股研究与报告流水线）生产——多条研究线 + 38 个定时任务全天候
> 产出选股与复盘报告，本项目是它的展示终端。

## 核心：依托 Muse 智能体

这个本地服务不是独立运行的软件，而是 **Muse 个人 AI 智能体**的
「手脚」之一。整套系统的分工是：

- **智能体在云端干活**：定时执行选股、复盘、学习任务，机械活全部
  脚本化（零 token 消耗），判断与取舍由智能体完成；报告经邮件交付，
  本服务在 Mac 上自动拉取、归档、展示，并把名单镜像进东方财富自选池。
- **一句话操控电脑**：用户在聊天里说一句「m2 里为啥还有绿的」
  「健康页加个磁盘剩余」，智能体经 Tailscale 组网 SSH 登录这台 Mac，
  自己定位问题、改代码、备份旧版、直装新版、重启服务、做健康验证，
  全程不用用户碰键盘。真实案例：某只双破黄线与 5 日线的股票滞留在
  动态自选池里，智能体上机查出是行情接口批量限流导致 MA5 缓存卡住、
  缺数据股票被「保留上轮状态」逻辑无限保留，当晚修复并装机验证；
  健康页新增的刷新状态、磁盘剩余、组网状态等七行监控，也是聊天里
  逐条点选、一次装好的。权限随时可收回：关掉远程登录或在组网后台
  踢掉设备即可。
- **自动更新两条通道**：一是半自动更新包（版本比较 + zip 一键安装，
  适合用户手动确认）；二是智能体 SSH 直装（备份 → 替换 → 重启 →
  健康页验证），适合聊天里当场改、当场装。选股脚本与口径同样由
  智能体维护迭代：回测发现问题 → 带数据提提案 → 用户拍板 → 落地
  并验证；两个 GitHub 仓库每半个月自动同步脱敏版。
- **安全边界**：智能体只做用户交代的事，动文件先备份，不碰账号
  密码，不参与交易下单；入仓代码全部脱敏，真实配置与令牌只存本地。

- **纯 Python 标准库**，零第三方依赖，单文件服务（`app.py`）
- 局域网可访问；可选 Cloudflare Tunnel / natapp 双隧道外网访问（带登录密码）
- 邮箱授权码只存本地配置文件
- 可选 Hammerspoon 窗口壳：菜单栏入口 + 标签页窗口，像原生应用一样用

![导航主页](docs/screenshots/home.png)

## 功能

**报告管理（核心）**

- 定时 IMAP 拉取（默认 5 分钟一趟，工作日竞价时段自动加密到 30 秒，
  周末自动放缓到 30 分钟；每趟最多取最近 5 封新报告）
- 报告按日期归档，列表只显示最近一天，其余进「历史报告」
- 全文检索（标题 + 正文，命中片段标红）
- 收藏分类：给报告打分类，收藏夹按分类分组浏览
- 抓文章：复制文章链接后一键抓取正文 + 评论，转成干净 HTML 存进报告列表
  （公众号图片自动下载到本地，绕开图床防盗链）
- 两段确认删除；已拉取邮件不会被重复拉回
- 授权码连续失效会弹 macOS 通知提醒

**开盘啦数据页**（公开接口，无需登录）

- 市场人气：实际涨停/跌停、11 档涨跌分布、涨跌家数、沪深量能与预测量能
- 板块强度排行（全量分页拉取，前五/后五/全部）
- 涨停、跌停名单按封单额排序
- 指数分时（上证/创业板/科创50/韩国 KOSPI）与盘中异动标注图
- 外围期货：日经225、纳指、A50、黄金、原油
- 复盘啦：盘面亮点、大幅回撤、涨停天梯、涨停原因；大盘直播

**东方财富快讯页**

- 财经要闻与全球 7×24 两个频道分开，热点新闻标红
- 快讯里的个股代码可点，直接跳转本地看盘软件（需 Hammerspoon 配合）

**外网访问与客户端（v104 新增）**

- Cloudflare Tunnel 快速隧道与 natapp 隧道双路并存，均由服务自己
  后台拉起（独立进程，服务重启不换地址）、自动重试；地址变化弹
  macOS 通知并邮件通知
- 外网地址页：两条隧道地址并列 + 各自复制/浏览器打开、安卓 APK /
  Windows 客户端下载、有密码/免密选项、隧道日志与重启按钮、
  外网访问日志
- 局域网一直免密；外网可设登录密码（用户名任意）；浏览器页与
  设置页可再单独设密码（外网两道、记住 10 天）
- 浏览器页：借 Mac 网络代理打开网页（地址栏回车/关键词搜索，
  禁访问局域网地址防扫内网），客户端上不了网时也能用
- 设置页「外网与工具模块」开关：外网地址/节点/健康/浏览器
  可整体关掉（入口隐藏且页面打不开）
- Windows 客户端在 `windows-client/`（Go + WebView2，源码入仓，
  exe 自行构建，见该目录 README）

**自动同步与自动令牌（v104 新增）**

- 报告里的正式名单自动写入东方财富自选分组（本地文件 + 网页版
  自选云端镜像，同日追加去重、隔日清空；买点/黄线走强名单进
  第二分组），写入不再需要重启看盘软件
- 东方财富 Cookie、知识星球令牌、雪球/淘股吧/韭研公社 Cookie
  均可从本机 Chrome 自动读取刷新（首次读取需在钥匙串授权框点
  「始终允许」），不用再手动粘贴
- 节点页：每日订阅邮件的链接自动解析展示，带复制按钮
- 服务健康页：隧道/密码/邮件/自选池/Cookie/令牌逐项红绿灯
- 列表页开着自动刷新：新报告到了自动冒出来

**设置**

- 邮件拉取、开盘啦、快讯三组自动刷新开关与频率（可填任意数值）
- 开盘啦 / 快讯带模块总开关：关掉后入口全部隐藏、页面停用
- 设置保存在本地 `settings.json`，改动约 10 秒内生效

## 界面预览

> 桌面截图为演示数据渲染；手机截图为真实使用界面（2026-12-18）。

| 导航主页 | 报告列表 |
| --- | --- |
| ![home](docs/screenshots/home.png) | ![reports](docs/screenshots/reports.png) |

| 开盘啦数据 | 东财快讯 |
| --- | --- |
| ![kpl](docs/screenshots/kpl.png) | ![news](docs/screenshots/news.png) |

| 设置 |
| --- |
| ![settings](docs/screenshots/settings.png) |

### 手机端实拍

导航主页：报告按时间倒序、快捷入口一排直达。
![导航主页](docs/screenshots/mobile-home.svg)

报告列表：左侧分类侧边栏（竞价/盘中滚动/买点·黄线/八份/逻辑线等），
点行打开完整版。
![报告列表](docs/screenshots/mobile-report-list.svg)

竞价简版：09:25 竞价定格后的四线正式名单，一句话结论在前。
![竞价简版](docs/screenshots/mobile-auction-brief.svg)

竞价超预期 + 深水低开：深水段与超预期主体分段展示。
![竞价超预期](docs/screenshots/mobile-auction-surprise.svg)

盘中滚动：每趟正式名单表格，涨幅红绿着色、理由折叠。
![盘中滚动](docs/screenshots/mobile-rolling.svg)

买点·黄线：买点型与黄线回收选股按 20 分钟窗口合并推送。
![买点黄线](docs/screenshots/mobile-buy-point-list.svg)

四线八份午间：午间预期验证 + 下午方向排序在名单之前。
![四线八份](docs/screenshots/mobile-eight-pack.svg)

逻辑线盘中：逻辑判定逐条给成立/待验证结论，正式名单可为 0 只。
![逻辑线盘中](docs/screenshots/mobile-logic-intraday.svg)

逻辑线晚间汇总：全天正式票逐只验证与处置、明日候选。
![逻辑线晚间汇总](docs/screenshots/mobile-logic-evening.svg)

全天提及收盘回测：各线胜率与提及后变化总表。
![提及回测](docs/screenshots/mobile-backtest.svg)

服务健康页：隧道、邮件、东财自选池、磁盘、组网等部件红绿灯。
![健康页](docs/screenshots/mobile-health.svg)

盘中滚动列表：一天十余趟滚动与方向报告按分类归档。
![滚动列表](docs/screenshots/mobile-rolling-list.svg)

逻辑线列表：盘中增量与收盘验证单独成类。
![逻辑线列表](docs/screenshots/mobile-logic-list.svg)

消息汇总列表：早间/午间/晚间汇总与盘前消息。
![消息汇总](docs/screenshots/mobile-messages-list.svg)

收藏夹：划线重点自动汇总、收藏报告按分类浏览。
![收藏夹](docs/screenshots/mobile-favorites.svg)

星球投研：两个知识星球本地抓取存档（标题区已模糊）。
![星球投研](docs/screenshots/mobile-planet.svg)

外网地址页：双隧道地址、客户端下载、隧道与访问日志。
![外网地址](docs/screenshots/mobile-tunnel.svg)

节点订阅页：每日订阅链接自动解析、点复制粘贴到客户端。
![节点订阅](docs/screenshots/mobile-nodes.svg)

设置页：各模块开关与频率、令牌与密码只存本机。
![设置](docs/screenshots/mobile-settings.svg)

## 系统要求

- macOS（launchd 托管；窗口壳需要 [Hammerspoon](https://www.hammerspoon.org)，可选）
- 系统自带 python3（没有的话先运行 `xcode-select --install`）
- 一个开启了 IMAP 的邮箱（以 163 邮箱为例，其他支持 IMAP 的邮箱改配置即可）

## 安装

1. 在邮箱网页版开启 IMAP 并生成**客户端授权码**
   （163：设置 → POP3/SMTP/IMAP → 开启 IMAP → 短信验证后生成；
   授权码不是邮箱密码，可随时删除重发）
2. 下载本仓库，双击 `install.command`，按提示输入：
   - 接收报告的邮箱地址
   - 报告发件人邮箱（只有这个地址发来的邮件会被当作报告拉取）
   - 客户端授权码（输入时不显示，正常）
3. 装完自动打开导航主页 `http://127.0.0.1:8765/home`

> 通过 git clone 下载时，若双击 `install.command` 没反应，先在终端执行一次 `chmod +x install.command start.command`（git 快照不保留可执行位）

服务由 launchd 托管，开机自启、崩溃自动拉起；手动启动可双击 `start.command`。

窗口壳（可选）：安装脚本会把 `muse-reports.lua` 放进 `~/.hammerspoon/`，
再在 `~/.hammerspoon/init.lua` 末尾加一行 `pcall(require, "muse-reports")`
并 Reload Config，即可获得菜单栏「📈 报告」入口和标签页窗口。

## 配置

安装时生成的 `config.json` 位于
`~/Library/Application Support/MailReports/config.json`（权限 600）：

| 字段 | 说明 |
| --- | --- |
| `email` | 接收报告的邮箱地址 |
| `auth_code` | IMAP 客户端授权码（**不要提交到任何仓库**） |
| `from_addr` | 报告发件人邮箱，按它过滤邮件 |
| `reports_dir` | 报告存放目录，默认 `~/选股报告` |
| `imap_host` / `imap_port` | IMAP 服务器，163 为 `imap.163.com:993` |
| `interval_sec` | 自动拉取基础间隔（秒），默认 300 |
| `lookback_days` | 拉取回溯天数，默认 4 |
| `web_password` | 外网登录密码（可选，空=免密；局域网始终免密） |
| `browser_password` | 浏览器页外网密码（可选，只存本地） |
| `settings_password` | 设置页外网密码（可选，只存本地） |
| `natapp_token` | natapp 隧道 Token（可选，在设置页填，只存本地） |
| `tunnel_enabled` | 是否自动拉起 Cloudflare 隧道，默认 true |
| `youzi_push_to` | 文章推送目标邮箱（可选） |

仓库里有 `config.example.json` 可参考。运行期设置（各模块开关与频率）
保存在同目录的 `settings.json`，在网页「⚙ 设置」里改。

## 目录结构

```
.
├── app.py                      # 本地服务（单文件，标准库实现）
├── muse-reports.lua            # Hammerspoon 窗口壳（可选）
├── com.muse.mailreports.plist  # launchd 配置模板
├── install.command             # 一键安装（双击）
├── start.command               # 手动启动
├── config.example.json         # 配置示例
├── windows-client/             # Windows 客户端（Go + WebView2）
├── nav_wallpaper.jpg           # 导航页壁纸（可选，缺失时用深色底）
└── docs/screenshots/           # 说明截图（演示数据）
```

## 隐私与安全

- 默认只在本机/局域网访问；外网隧道为可选功能，可设登录密码，
  访问日志只存本机
- 邮箱授权码只出现在本机 `config.json`（权限 600），不经过任何服务器
- 本仓库不包含任何真实配置、邮件内容或报告数据；
  `config.json`、`settings.json`、报告目录已列入 `.gitignore`

## 关联项目

- **上游系统**：[ashare-report-system](https://github.com/tfbabi/ashare-report-system)
  ——生产这些报告的研究流水线：研究线说明、任务矩阵、数据源口径、
  交付规范与自研工具代码都在那边

## 文档

- [工具清单与部署说明](docs/TOOLS.md)：Hammerspoon、东方财富经典版、
  cloudflared、Chrome Cookie 读取原理等
- [更新日志](CHANGELOG.md)：每次发版同步更新 README 功能清单与
  CHANGELOG，按版本记录主要变化

## 免责声明

个人学习项目。行情与快讯数据来自第三方公开接口（开盘啦、东方财富、
腾讯、新浪等），版权归原方所有；本项目与上述公司无关，
也不构成任何投资建议。

## License

MIT
