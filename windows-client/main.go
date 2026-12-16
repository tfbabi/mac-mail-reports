package main

import (
	"os"
	"path/filepath"
	"strings"

	webview "github.com/jchv/go-webview2"
)

func main() {
	dir, _ := os.UserConfigDir()
	cfgDir := filepath.Join(dir, "XuanguReports")
	os.MkdirAll(cfgDir, 0755)
	cfgFile := filepath.Join(cfgDir, "url.txt")
	url := ""
	if b, err := os.ReadFile(cfgFile); err == nil {
		url = strings.TrimSpace(string(b))
	}
	w := webview.NewWithOptions(webview.WebViewOptions{
		Debug:     false,
		AutoFocus: true,
		WindowOptions: webview.WindowOptions{
			Title:  "选股报告",
			Width:  1280,
			Height: 860,
			IconId: 0,
			Center: true,
		},
	})
	if w == nil {
		return
	}
	defer w.Destroy()
	w.Bind("saveUrl", func(u string) {
		u = strings.TrimRight(strings.TrimSpace(u), "/")
		os.WriteFile(cfgFile, []byte(u), 0644)
		w.Navigate(u + "/home")
	})
	if url == "" {
		w.SetHtml(`<!DOCTYPE html><html lang="zh"><head><meta charset="utf-8">
<style>body{font-family:sans-serif;padding:40px}input{width:520px;padding:8px;font-size:15px}
button{padding:8px 20px;font-size:15px}</style></head><body>
<h2>选股报告</h2><p>填服务地址（外网隧道地址或局域网地址）：</p>
<input id="u" placeholder="https://xxx.trycloudflare.com">
<button onclick="saveUrl(document.getElementById('u').value)">打开</button>
</body></html>`)
	} else {
		w.Navigate(url + "/home")
	}
	w.Run()
}
