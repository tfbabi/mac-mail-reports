# Windows 客户端

选股报告服务的 Windows 桌面客户端：Go + WebView2，单 exe，
首次打开填服务地址（外网隧道地址或局域网地址），之后记住直接进报告。

## 构建

需要 Go 1.21+，在任意平台交叉编译：

```bash
GOOS=windows GOARCH=amd64 CGO_ENABLED=0 go build -ldflags "-H windowsgui" -o xuangu-reports.exe .
```

运行时需要 WebView2 Runtime（Windows 10/11 一般自带；
没有的话去微软官网装 Evergreen Bootstrapper）。

地址保存在 `%APPDATA%\XuanguReports\url.txt`，隧道地址变了改这个文件即可。
