-- EMJump · Hammerspoon 版 v3.1
-- 链接格式：hammerspoon://emjump?code=688322
-- 收到后：拉起东方财富经典版，等它到前台，敲入代码回车跳个股。
-- v3.1：主体退回 v2 的稳妥打法（open 拉起＋waitUntil＋原延时，v3 的
-- Esc 预敲和 launchOrFocus 已撤——点一次卡死疑似由它们引起）；只保留
-- 一项新东西：连点多只时作废上一次没跑完的动作，防止两串代码叠加。
local emjumpPending = {}
local function emjumpCancel()
  for _, t in ipairs(emjumpPending) do
    pcall(function() t:stop() end)
  end
  emjumpPending = {}
end
local function emjumpTrack(t)
  table.insert(emjumpPending, t)
  return t
end

hs.urlevent.bind("emjump", function(eventName, params, senderPID, fullURL)
  local code = nil
  if params and params.code then code = string.match(tostring(params.code), "(%d+)") end
  if not code and fullURL then code = string.match(fullURL, "(%d+)") end
  if not code then return end
  emjumpCancel()
  hs.execute("open -a '/Applications/东方财富经典版.app'")
  local waiter = hs.timer.waitUntil(function()
    local app = hs.application.frontmostApplication()
    return app ~= nil and string.find(app:name() or "", "东方财富") ~= nil
  end, function()
    emjumpTrack(hs.timer.doAfter(0.3, function()
      hs.eventtap.keyStrokes(code)
      emjumpTrack(hs.timer.doAfter(0.4, function()
        hs.eventtap.keyStroke({}, "return")
      end))
    end))
  end, 0.2, 10)
  emjumpTrack(waiter)
end)

-- Muse 选股报告窗口（install.command 添加）
pcall(require, "muse-reports")

-- 报告窗口全屏切换（2026-11-07 追加）：报告页「全屏」按钮经服务走
-- hammerspoon://togglefs 触发。绑定放在 init.lua 末尾、模块加载之后
-- （同名事件以后注册的为准），且不依赖报告模块的内部变量——按窗口
-- 枚举找 Hammerspoon 名下、标题不是 Console 的窗口（即报告窗口）。
hs.urlevent.bind("togglefs", function()
  for _, w in ipairs(hs.window.allWindows()) do
    local app = w:application()
    if app and app:name() == "Hammerspoon"
       and w:title() ~= "Hammerspoon Console" then
      w:setFullScreen(not w:isFullScreen())
      return
    end
  end
end)
