// allow: SIZE_OK - Legacy Activity owns Bluetooth HID, connection, and programmatic touchpad UI;
// split requires a dedicated behavior-preserving refactor outside the focused 0.2.1 release.
package com.tygb99.phonepad

import android.Manifest
import android.annotation.SuppressLint
import android.app.Activity
import android.bluetooth.BluetoothAdapter
import android.bluetooth.BluetoothClass
import android.bluetooth.BluetoothDevice
import android.bluetooth.BluetoothHidDevice
import android.bluetooth.BluetoothHidDeviceAppSdpSettings
import android.bluetooth.BluetoothManager
import android.bluetooth.BluetoothProfile
import android.content.Intent
import android.content.pm.ActivityInfo
import android.content.pm.PackageManager
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.provider.Settings
import android.util.Log
import android.view.Gravity
import android.view.HapticFeedbackConstants
import android.view.KeyEvent
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.Window
import android.window.OnBackInvokedCallback
import android.window.OnBackInvokedDispatcher
import android.widget.Button
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import java.time.LocalDate
import java.util.Locale
import java.util.concurrent.Executor
import kotlin.math.abs
import kotlin.math.roundToInt

class MainActivity : Activity() {
    private lateinit var bluetoothManager: BluetoothManager
    private lateinit var statusText: TextView
    private lateinit var deviceText: TextView
    private lateinit var hostText: TextView
    private lateinit var reportText: TextView
    private lateinit var trackpadHintText: TextView
    private lateinit var connectionStatusChip: TextView
    private lateinit var dragButton: Button
    private lateinit var connectionDrawer: FrameLayout
    private lateinit var connectionDrawerButton: Button
    private lateinit var languageToggleButton: Button
    private lateinit var compactHostOsButton: Button
    private lateinit var hostOsButton: Button
    private lateinit var discoverableButton: Button
    private lateinit var previousHostButton: Button
    private lateinit var nextHostButton: Button
    private lateinit var connectButton: Button
    private lateinit var disconnectButton: Button
    private lateinit var removeBondButton: Button
    private lateinit var guideToggleButton: Button
    private lateinit var guideBox: TextView
    private lateinit var debugToggleButton: Button
    private lateinit var advancedToggleButton: Button
    private lateinit var advancedControls: LinearLayout
    private lateinit var trackpadSurface: FrameLayout
    private lateinit var doubleTapDragButton: Button
    private lateinit var scrollSpeedButton: Button

    private var hidDevice: BluetoothHidDevice? = null
    private var activeHost: BluetoothDevice? = null
    private var appRegistered = false
    private var pendingRegister = false
    private var dragMode = false
    private var lastX = 0f
    private var lastY = 0f
    private var gestureDistance = 0f
    private var gestureDownX = 0f
    private var gestureDownY = 0f
    private var gestureMaxNetPx = 0f
    private var gestureMoveCount = 0
    private var usingScrollGesture = false
    private var doubleTapDragEnabled = false
    private var doubleTapDragActive = false
    private var lastTapUpTime = 0L
    private var lastTapX = 0f
    private var lastTapY = 0f
    private var scrollSpeedPreset = SCROLL_SPEED_DEFAULT
    private var bondedHosts: List<BluetoothDevice> = emptyList()
    private var selectedHostIndex = 0
    private var connectionState = BluetoothProfile.STATE_DISCONNECTED
    private var sentReportCount = 0
    private var failedReportCount = 0
    private var lastReportSummary = "尚未发送"
    private var previousBluetoothName: String? = null
    private var activeScrollButton: Button? = null
    private var activeScrollWheel = 0
    private var guideExpanded = false
    private var debugExpanded = false
    private var advancedExpanded = false
    private var drawerBackCallbackRegistered = false
    private var drawerBackCallback: Any? = null
    private var autoSessionActive = false
    private var externalBluetoothFlowActive = false
    private var autoReconnectAttempted = false
    private var skipAutoReconnectOnce = false
    private var pendingAutoReconnectAddress: String? = null
    private var pendingDiscoverableRequest = false
    private var pendingConnectionAddress: String? = null
    private var pendingConnectionReason: String? = null
    private var pendingHostSwitchAddress: String? = null
    private var pendingHostSwitchReason: String? = null
    private var timedOutConnectionAddress: String? = null
    private var preDiscoverableBondedAddresses: Set<String> = emptySet()
    private var hidForegroundServiceRunning = false
    private var compactHostOsDownTimeMs = 0L
    private var compactHostOsPressCycled = false
    private var compactHostOsPressCanceled = false

    private val mainHandler = Handler(Looper.getMainLooper())
    private val mainExecutor = Executor { command -> runOnUiThread(command) }
    private val compactHostOsLongPressRunnable = Runnable {
        if (HostInputPolicy.shouldCycleCompactHostOsPress(
                HostInputPolicy.COMPACT_HOST_OS_LONG_PRESS_MS,
                compactHostOsPressCycled,
            )
        ) {
            compactHostOsPressCycled = true
            compactHostOsButton.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
            cycleHostOsPreset()
        }
    }
    private val scrollRepeatRunnable = object : Runnable {
        override fun run() {
            val button = activeScrollButton ?: return
            val wheel = activeScrollWheel
            if (wheel == 0) return
            if (readyHostForInput(showStatus = false) == null) {
                stopContinuousScroll()
                return
            }
            if (!sendMouseReport(0, 0, currentButtons(), wheel, 0)) {
                stopContinuousScroll()
                refreshControls()
                return
            }
            button.postDelayed(this, scrollRepeatIntervalMs())
        }
    }

    private val sessionCleanupRunnable = Runnable {
        autoSessionActive = false
        autoReconnectAttempted = false
        skipAutoReconnectOnce = false
        pendingAutoReconnectAddress = null
        pendingDiscoverableRequest = false
        pauseInputSession("activity_stopped")
    }

    private val autoReconnectTimeoutRunnable = Runnable {
        val address = pendingAutoReconnectAddress ?: return@Runnable
        if (activeHost?.address == address && connectionState == BluetoothProfile.STATE_CONNECTING) {
            clearPendingConnection(address)
            activeHost = null
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            pendingAutoReconnectAddress = null
            setStatus("最近使用的 PC 自动重新连接无响应。请选择 PC 候选设备重新连接，或点击“连接新 PC”。")
            reconcileHidForegroundService("auto_reconnect_timeout")
            refreshControls()
        }
        pendingAutoReconnectAddress = null
    }

    @SuppressLint("MissingPermission")
    private val connectionTimeoutRunnable = Runnable {
        val address = pendingConnectionAddress ?: return@Runnable
        val reason = pendingConnectionReason ?: "unknown"
        val host = activeHost?.takeIf { it.address == address }
            ?: selectedHost()?.takeIf { it.address == address }
            ?: bluetoothAdapter?.bondedDevices?.firstOrNull { it.address == address }

        val hostState = host?.let { hidDevice?.getConnectionState(it) }
        clearPendingConnection(address)
        if (host != null && hostState != BluetoothProfile.STATE_CONNECTED) {
            timedOutConnectionAddress = address
            logHostDiagnostic("connect_timeout_$reason", host)
            hidDevice?.disconnect(host)
            if (activeHost?.address == address) activeHost = null
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            setStatus(connectionTimeoutMessage(reason, host))
            reconcileHidForegroundService("connect_timeout_$reason")
            refreshControls()
        }
    }

    private val bluetoothAdapter: BluetoothAdapter?
        get() = bluetoothManager.adapter

    private val serviceListener = object : BluetoothProfile.ServiceListener {
        override fun onServiceConnected(profile: Int, proxy: BluetoothProfile) {
            if (profile != BluetoothProfile.HID_DEVICE) return
            hidDevice = proxy as BluetoothHidDevice
            refreshBondedHosts(showStatus = false)
            setStatus("已打开 HID 配置文件，正在准备自动会话。")
            if (pendingRegister) {
                pendingRegister = false
                registerHidApp()
            } else {
                startInputSession()
            }
            refreshControls()
        }

        override fun onServiceDisconnected(profile: Int) {
            if (profile != BluetoothProfile.HID_DEVICE) return
            stopContinuousScroll()
            releaseAllMouseButtons("hid_profile_disconnected")
            releaseAllKeyboardKeys("hid_profile_disconnected")
            pendingAutoReconnectAddress = null
            pendingDiscoverableRequest = false
            clearPendingConnection()
            clearPendingHostSwitch()
            timedOutConnectionAddress = null
            mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
            hidDevice = null
            activeHost = null
            appRegistered = false
            dragMode = false
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            stopHidForegroundService("hid_profile_disconnected")
            setStatus("HID 配置文件连接已断开。")
            refreshControls()
        }
    }

    private val hidCallback = object : BluetoothHidDevice.Callback() {
        override fun onAppStatusChanged(pluggedDevice: BluetoothDevice?, registered: Boolean) {
            appRegistered = registered
            refreshBondedHosts(showStatus = false)
            if (registered) {
                activeHost = pluggedDevice ?: connectedHost()
                setStatus("HID 会话已准备就绪，正在检查是否自动重新连接最近使用的 PC。")
                if (pendingDiscoverableRequest) {
                    requestDiscoverable()
                } else if (skipAutoReconnectOnce) {
                    skipAutoReconnectOnce = false
                    setStatus("已从连接新 PC 流程返回，正在检查 PC 候选设备。")
                } else {
                    attemptAutoReconnect()
                }
                reconcileHidForegroundService("hid_app_status_changed")
            } else {
                clearPendingConnection()
                clearPendingHostSwitch()
                pendingDiscoverableRequest = false
                activeHost = null
                dragMode = false
                connectionState = BluetoothProfile.STATE_DISCONNECTED
                stopHidForegroundService("hid_app_unregistered")
                setStatus("HID 应用注册已取消。")
            }
            refreshControls()
        }

        override fun onConnectionStateChanged(device: BluetoothDevice?, state: Int) {
            connectionState = state
            logHostDiagnostic("callback_state_${state.toConnectionLabel()}", device)
            when (state) {
                BluetoothProfile.STATE_CONNECTED -> {
                    activeHost = device
                    pendingAutoReconnectAddress = null
                    clearPendingConnection()
                    clearPendingHostSwitch()
                    if (timedOutConnectionAddress == device?.address) timedOutConnectionAddress = null
                    mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
                    device?.rememberSuccessfulHost()
                    refreshBondedHosts(showStatus = false)
                    startHidForegroundService("host_connected")
                    setStatus("已连接到主机：${device.safeLabel()}")
                }
                BluetoothProfile.STATE_CONNECTING -> {
                    startHidForegroundService("host_connecting")
                    setStatus("正在连接主机：${device.safeLabel()}")
                }
                BluetoothProfile.STATE_DISCONNECTING -> {
                    stopContinuousScroll()
                    releaseAllMouseButtons("host_disconnecting")
                    releaseAllKeyboardKeys("host_disconnecting")
                    if (
                        timedOutConnectionAddress != device?.address &&
                        pendingConnectionAddress == null &&
                        pendingHostSwitchAddress == null
                    ) {
                        setStatus("正在断开主机连接：${device.safeLabel()}")
                    }
                }
                BluetoothProfile.STATE_DISCONNECTED -> {
                    stopContinuousScroll()
                    releaseAllMouseButtons("host_disconnected")
                    releaseAllKeyboardKeys("host_disconnected")
                    if (doubleTapDragActive) doubleTapDragActive = false
                    val wasAutoReconnect = pendingAutoReconnectAddress == device?.address
                    val wasPendingConnection = pendingConnectionAddress == device?.address
                    val wasTimedOutConnection = timedOutConnectionAddress == device?.address
                    val hasOtherPendingConnection = pendingConnectionAddress != null && !wasPendingConnection
                    val hasPendingHostSwitch = pendingHostSwitchAddress != null
                    if (wasAutoReconnect) {
                        pendingAutoReconnectAddress = null
                        mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
                        setStatus("自动重新连接最近使用的 PC 失败。请选择 PC 候选设备重新连接，或点击“连接新 PC”。")
                    }
                    if (wasPendingConnection) {
                        clearPendingConnection(device?.address)
                        setStatus("连接主机失败：${device.safeLabel()}。 请先在 Windows 蓝牙设置中删除该设备，然后通过“连接新 PC”重新配对。")
                    }
                    if (activeHost?.address == device?.address) activeHost = null
                    dragMode = false
                    if (hasPendingHostSwitch) {
                        setStatus("上一个主机连接已断开，正在准备连接下一个主机。")
                        attemptPendingHostSwitch()
                    } else if (!wasAutoReconnect && !wasPendingConnection && !wasTimedOutConnection && !hasOtherPendingConnection) {
                        setStatus("主机连接已断开。")
                    }
                    if (!hasPendingHostSwitch) {
                        reconcileHidForegroundService("host_disconnected")
                    }
                }
            }
            refreshControls()
        }

        override fun onVirtualCableUnplug(device: BluetoothDevice?) {
            stopContinuousScroll()
            releaseAllMouseButtons("virtual_cable_unplug")
            releaseAllKeyboardKeys("virtual_cable_unplug")
            if (pendingAutoReconnectAddress == device?.address) {
                pendingAutoReconnectAddress = null
                mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
            }
            clearPendingConnection(device?.address)
            clearPendingHostSwitch(device?.address)
            if (timedOutConnectionAddress == device?.address) timedOutConnectionAddress = null
            if (activeHost?.address == device?.address) activeHost = null
            dragMode = false
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            stopHidForegroundService("virtual_cable_unplug")
            setStatus("虚拟电缆连接已断开。")
            refreshControls()
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_LANDSCAPE
        super.onCreate(savedInstanceState)
        requestWindowFeature(Window.FEATURE_NO_TITLE)
        bluetoothManager = getSystemService(BluetoothManager::class.java)
        loadInputSettings()
        setContentView(buildContentView())
        updateDeviceText()
        refreshBondedHosts(showStatus = false)
        refreshCompatibility()
        refreshControls()
    }

    override fun onStart() {
        super.onStart()
        mainHandler.removeCallbacks(sessionCleanupRunnable)
        if (!autoSessionActive) {
            autoSessionActive = true
            autoReconnectAttempted = false
            skipAutoReconnectOnce = false
            pendingAutoReconnectAddress = null
            pendingDiscoverableRequest = false
        }
        val returnedFromBluetoothFlow = externalBluetoothFlowActive
        if (externalBluetoothFlowActive) externalBluetoothFlowActive = false
        if (returnedFromBluetoothFlow) skipAutoReconnectOnce = true
        startInputSession()
        if (returnedFromBluetoothFlow) {
            mainHandler.postDelayed({ handleReturnFromNewPcFlow() }, NEW_PAIRING_SCAN_DELAY_MS)
        }
    }

    override fun onResume() {
        super.onResume()
        if (externalBluetoothFlowActive) externalBluetoothFlowActive = false
    }

    override fun onStop() {
        stopContinuousScroll()
        if (externalBluetoothFlowActive) {
            mainHandler.removeCallbacks(sessionCleanupRunnable)
            mainHandler.postDelayed(sessionCleanupRunnable, EXTERNAL_FLOW_STOP_GRACE_MS)
            super.onStop()
            return
        }
        mainHandler.removeCallbacks(sessionCleanupRunnable)
        mainHandler.postDelayed(sessionCleanupRunnable, SESSION_STOP_GRACE_MS)
        super.onStop()
    }

    @SuppressLint("MissingPermission")
    override fun onDestroy() {
        mainHandler.removeCallbacks(sessionCleanupRunnable)
        unregisterDrawerBackCallback()
        stopInputSession("activity_destroyed", closeProfile = true)
        super.onDestroy()
    }

    override fun onKeyUp(keyCode: Int, event: KeyEvent?): Boolean {
        if (keyCode == KeyEvent.KEYCODE_BACK && isConnectionPanelVisible()) {
            hideConnectionPanel()
            return true
        }
        return super.onKeyUp(keyCode, event)
    }

    override fun onRequestPermissionsResult(
        requestCode: Int,
        permissions: Array<out String>,
        grantResults: IntArray,
    ) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode != NEARBY_DEVICES_REQUEST) return
        val granted = grantResults.isNotEmpty() && grantResults.all { it == PackageManager.PERMISSION_GRANTED }
        if (granted) {
            setStatus("已授予附近设备权限。")
            refreshBondedHosts(showStatus = false)
            startInputSession()
        } else {
            pendingRegister = false
            setStatus("需要“附近设备”权限。未授予权限时，无法启动 HID 会话或连接主机。")
        }
        refreshControls()
    }

    private fun buildContentView(): View {
        val root = FrameLayout(this).apply {
            setBackgroundColor(COLOR_BACKGROUND)
            setPadding(dp(16), dp(14), dp(16), dp(14))
        }
        root.setOnApplyWindowInsetsListener { view, insets ->
            @Suppress("DEPRECATION")
            view.setPadding(
                insets.systemWindowInsetLeft + dp(16),
                insets.systemWindowInsetTop + dp(10),
                insets.systemWindowInsetRight + dp(16),
                insets.systemWindowInsetBottom + dp(10),
            )
            insets
        }

        val touchpadPanel = buildTouchpadPanel()
        root.addView(
            touchpadPanel,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT,
            ),
        )

        connectionDrawer = FrameLayout(this).apply {
            visibility = View.GONE
            isClickable = true
            setBackgroundColor(COLOR_DRAWER_SCRIM)
            setOnClickListener { hideConnectionPanel() }
        }
        val connectionPanel = buildConnectionPanel().apply {
            setOnClickListener { }
        }
        connectionDrawer.addView(
            connectionPanel,
            FrameLayout.LayoutParams(
                clampedPanelWidth(preferredDp = 430, maxWidthFraction = 0.85f),
                ViewGroup.LayoutParams.MATCH_PARENT,
                Gravity.START,
            ),
        )
        root.addView(
            connectionDrawer,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT,
            ),
        )

        return root
    }

    private fun buildConnectionPanel(): View {
        val column = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(16), dp(14), dp(16), dp(14))
        }

        val titleRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        titleRow.addView(
            TextView(this).apply {
                text = getString(R.string.app_name)
                textSize = 24f
                setTextColor(Color.WHITE)
                typeface = Typeface.DEFAULT_BOLD
            },
            LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f),
        )
        titleRow.addView(actionButton("关闭") { hideConnectionPanel() }, fixedButtonParams(92))
        column.addView(titleRow, matchWrap())

        deviceText = TextView(this).apply {
            textSize = 13f
            setTextColor(COLOR_MUTED)
            setPadding(0, dp(2), 0, dp(12))
        }
        column.addView(deviceText, matchWrap())

        column.addView(sectionLabel("连接区域"), matchWrap(bottom = 8))

        statusText = infoBox()
        column.addView(statusText, matchWrap(bottom = 10))

        discoverableButton = actionButton("连接新 PC") { requestDiscoverable() }
        column.addView(discoverableButton, matchWrap(bottom = 10))

        hostText = infoBox()
        column.addView(hostText, matchWrap(bottom = 8))

        hostOsButton = actionButton("自动检测", ::cycleHostOsPreset)
        column.addView(hostOsButton, matchWrap(bottom = 8))

        previousHostButton = actionButton("上一个", ::selectPreviousHost)
        nextHostButton = actionButton("下一个", ::selectNextHost)
        column.addView(buttonRow(previousHostButton, nextHostButton), matchWrap(bottom = 8))

        connectButton = actionButton("连接/切换主机", ::connectSelectedHost)
        disconnectButton = actionButton("断开连接", ::disconnectActiveHost)
        column.addView(buttonRow(connectButton, disconnectButton), matchWrap(bottom = 8))

        guideToggleButton = actionButton("查看操作指南") {
            guideExpanded = !guideExpanded
            refreshControls()
        }
        column.addView(guideToggleButton, matchWrap(bottom = 8))
        guideBox = infoBox().apply { text = setupGuideText() }
        column.addView(guideBox, matchWrap(bottom = 8))

        debugToggleButton = actionButton("查看发送计数") {
            debugExpanded = !debugExpanded
            refreshControls()
        }
        column.addView(debugToggleButton, matchWrap(bottom = 8))
        reportText = infoBox()
        column.addView(reportText, matchWrap(bottom = 8))

        advancedToggleButton = actionButton("查看高级连接工具") {
            advancedExpanded = !advancedExpanded
            refreshControls()
        }
        column.addView(advancedToggleButton, matchWrap(bottom = 8))
        advancedControls = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            addView(
                buttonRow(
                    actionButton("权限", ::requestNearbyDevicePermissions),
                    actionButton("蓝牙设置", ::openBluetoothSettings),
                ),
                matchWrap(bottom = 8),
            )
            addView(
                buttonRow(
                    actionButton("刷新列表") { refreshBondedHosts(showStatus = true) },
                    actionButton("配对设置", ::openBluetoothSettings),
                ),
                matchWrap(bottom = 8),
            )
            removeBondButton = actionButton("删除 Android 配对", ::removeSelectedHostBond)
            addView(removeBondButton, matchWrap())
        }
        column.addView(advancedControls, matchWrap())

        return ScrollView(this).apply {
            background = rounded(COLOR_PANEL, dp(8), COLOR_STROKE)
            isFillViewport = true
            addView(column)
        }
    }

    @SuppressLint("ClickableViewAccessibility", "SetTextI18n")
    private fun buildTouchpadPanel(): View {
        val panel = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(dp(16), dp(14), dp(16), dp(14))
            background = rounded(COLOR_PANEL_ALT, dp(8), COLOR_STROKE)
        }

        val touchpadColumn = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        touchpadColumn.addView(
            TextView(this).apply {
                text = "触控板模式"
                textSize = 22f
                setTextColor(Color.WHITE)
                typeface = Typeface.DEFAULT_BOLD
            },
            matchWrap(bottom = 2),
        )
        touchpadColumn.addView(
            TextView(this).apply {
                text = "单指移动 · 双指滚动 · 轻触点击"
                textSize = 13f
                setTextColor(COLOR_MUTED)
            },
            matchWrap(bottom = 10),
        )

        trackpadSurface = FrameLayout(this).apply {
            isClickable = true
            isFocusable = true
            background = rounded(COLOR_TRACKPAD, dp(8), COLOR_TRACKPAD_STROKE)
            setOnTouchListener(::handleTrackpadTouch)
        }
        trackpadHintText = TextView(this).apply {
            text = "正在准备 HID 自动会话"
            textSize = 17f
            setTextColor(COLOR_TRACKPAD_LABEL)
            gravity = Gravity.CENTER
            setPadding(dp(18), 0, dp(18), 0)
        }
        trackpadSurface.addView(
            trackpadHintText,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT,
            ),
        )
        touchpadColumn.addView(
            trackpadSurface,
            LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f),
        )
        panel.addView(
            touchpadColumn,
            LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f).apply {
                rightMargin = dp(14)
            },
        )

        val controlsColumn = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
        }
        fun controlButton(text: String, onClick: () -> Unit): Button {
            return actionButton(text, onClick).apply {
                minHeight = 0
                minimumHeight = 0
                setPadding(dp(4), 0, dp(4), 0)
            }
        }
        fun controlScrollButton(text: String, direction: Int): Button {
            return scrollButton(text, direction).apply {
                minHeight = 0
                minimumHeight = 0
                setPadding(dp(4), 0, dp(4), 0)
            }
        }
        // 화면 확대(밀도)와 무관하게 모든 줄이 패널 높이 안에 들어오도록 줄마다 남은 높이를 균등 분배한다.
        fun fillRow(bottom: Int = 6): LinearLayout.LayoutParams {
            return LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f).apply {
                bottomMargin = dp(bottom)
            }
        }
        fun controlRow(vararg buttons: Button): LinearLayout {
            return buttonRow(*buttons).apply {
                buttons.forEach { it.layoutParams.height = ViewGroup.LayoutParams.MATCH_PARENT }
            }
        }

        connectionStatusChip = statusChip().apply {
            minHeight = 0
            minimumHeight = 0
        }
        controlsColumn.addView(connectionStatusChip, fillRow())

        compactHostOsButton = controlButton("自动") {
            setStatus("主机操作系统设置已锁定：长按至少 1 秒以更改。")
        }
        compactHostOsButton.setOnTouchListener { view, event ->
            when (event.actionMasked) {
                MotionEvent.ACTION_DOWN -> {
                    view.isPressed = true
                    compactHostOsDownTimeMs = event.eventTime
                    compactHostOsPressCycled = false
                    compactHostOsPressCanceled = false
                    mainHandler.postDelayed(
                        compactHostOsLongPressRunnable,
                        HostInputPolicy.COMPACT_HOST_OS_LONG_PRESS_MS,
                    )
                    true
                }
                MotionEvent.ACTION_MOVE -> {
                    if (!compactHostOsPressCanceled && event.isOutside(view)) {
                        compactHostOsPressCanceled = true
                        mainHandler.removeCallbacks(compactHostOsLongPressRunnable)
                        view.isPressed = false
                    }
                    true
                }
                MotionEvent.ACTION_UP -> {
                    mainHandler.removeCallbacks(compactHostOsLongPressRunnable)
                    val pressDurationMs = event.eventTime - compactHostOsDownTimeMs
                    if (!compactHostOsPressCanceled &&
                        HostInputPolicy.shouldCycleCompactHostOsPress(pressDurationMs, compactHostOsPressCycled)
                    ) {
                        compactHostOsPressCycled = true
                        view.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
                        cycleHostOsPreset()
                    } else if (!compactHostOsPressCanceled && !compactHostOsPressCycled) {
                        view.performClick()
                    }
                    view.isPressed = false
                    compactHostOsDownTimeMs = 0L
                    compactHostOsPressCycled = false
                    compactHostOsPressCanceled = false
                    true
                }
                MotionEvent.ACTION_CANCEL -> {
                    mainHandler.removeCallbacks(compactHostOsLongPressRunnable)
                    view.isPressed = false
                    compactHostOsDownTimeMs = 0L
                    compactHostOsPressCycled = false
                    compactHostOsPressCanceled = false
                    true
                }
                else -> true
            }
        }
        controlsColumn.addView(compactHostOsButton, fillRow())

        controlsColumn.addView(
            controlRow(
                controlButton("中/英", ::sendLanguageToggle).also { languageToggleButton = it },
                controlButton("连接", ::showConnectionPanel).also { connectionDrawerButton = it },
            ),
            fillRow(),
        )

        controlsColumn.addView(
            controlRow(
                controlButton("左键点击") { clickMouse(LEFT_BUTTON) },
                controlButton("右键点击") { clickMouse(RIGHT_BUTTON) },
            ),
            fillRow(),
        )

        controlsColumn.addView(
            controlRow(
                controlScrollButton("向上滚动 ↑", SCROLL_UP),
                controlScrollButton("向下滚动 ↓", SCROLL_DOWN),
            ),
            fillRow(),
        )

        dragButton = controlButton("拖拽", ::toggleDragMode)
        controlsColumn.addView(
            controlRow(
                controlButton("测试移动") { sendMouseReport(35, 0, currentButtons(), 0, 0) },
                dragButton,
            ),
            fillRow(),
        )

        doubleTapDragButton = controlButton("", ::toggleDoubleTapDrag)
        scrollSpeedButton = controlButton("", ::cycleScrollSpeed)
        controlsColumn.addView(controlRow(doubleTapDragButton, scrollSpeedButton), fillRow(bottom = 0))

        panel.addView(
            controlsColumn,
            LinearLayout.LayoutParams(
                clampedPanelWidth(preferredDp = 300, maxWidthFraction = 0.44f),
                ViewGroup.LayoutParams.MATCH_PARENT,
            ),
        )

        return panel
    }

    private fun updateDeviceText() {
        deviceText.text = String.format(
            Locale.US,
            "%s %s · Android %s(API %d) · 目标 SDK 36 · 横屏",
            Build.MANUFACTURER.replaceFirstChar { it.titlecase(Locale.US) },
            Build.MODEL,
            Build.VERSION.RELEASE,
            Build.VERSION.SDK_INT,
        )
    }

    private fun refreshCompatibility() {
        val adapter = bluetoothAdapter
        when {
            adapter == null -> setStatus("找不到蓝牙适配器。")
            !adapter.isEnabled -> setStatus("蓝牙已关闭。开启蓝牙后将自动准备 HID 会话。")
            hasNearbyDevicePermissions() -> setStatus("已准备就绪，应用将自动准备 HID 会话。")
            else -> setStatus("授予“附近设备”权限后，将自动准备 HID 会话。")
        }
    }

    private fun refreshControls() {
        runOnUiThread {
            val hasPermissions = hasNearbyDevicePermissions()
            val adapterEnabled = bluetoothAdapter?.isEnabled == true
            val host = connectedHost()
            val canUseBluetooth = hasPermissions && adapterEnabled
            val settingsHost = hostForInputSettings()
            val resolvedHostOs = resolvedHostOsPreset(settingsHost)
            discoverableButton.isEnabled = canUseBluetooth
            previousHostButton.isEnabled = bondedHosts.size > 1
            nextHostButton.isEnabled = bondedHosts.size > 1
            connectButton.isEnabled = canUseBluetooth && appRegistered && hidDevice != null && selectedHost() != null
            disconnectButton.isEnabled = canUseBluetooth && hidDevice != null && host != null
            removeBondButton.isEnabled = canUseBluetooth && selectedHost() != null
            guideBox.visibility = if (guideExpanded) View.VISIBLE else View.GONE
            reportText.visibility = if (debugExpanded) View.VISIBLE else View.GONE
            advancedControls.visibility = if (advancedExpanded) View.VISIBLE else View.GONE
            guideToggleButton.text = if (guideExpanded) "隐藏操作指南" else "查看操作指南"
            debugToggleButton.text = if (debugExpanded) "隐藏发送计数" else "查看发送计数"
            advancedToggleButton.text = if (advancedExpanded) "隐藏高级连接工具" else "查看高级连接工具"
            trackpadSurface.isEnabled = true
            dragButton.isEnabled = appRegistered
            dragButton.text = if (dragMode) "正在拖拽" else "拖拽"
            dragButton.background = rounded(
                if (dragMode) COLOR_DRAG_ACTIVE else COLOR_BUTTON,
                dp(8),
                if (dragMode) COLOR_DRAG_STROKE else COLOR_BUTTON_STROKE,
            )
            doubleTapDragButton.text = if (doubleTapDragEnabled) "双击拖拽：开" else "双击拖拽：关"
            doubleTapDragButton.background = rounded(
                if (doubleTapDragEnabled) COLOR_INPUT_ACTIVE else COLOR_BUTTON,
                dp(8),
                if (doubleTapDragEnabled) COLOR_INPUT_STROKE else COLOR_BUTTON_STROKE,
            )
            scrollSpeedButton.text = String.format(Locale.US, "滚动 %s", scrollSpeedLabel())
            hostOsButton.isEnabled = settingsHost != null
            hostOsButton.text = hostOsControlText(settingsHost)
            compactHostOsButton.isEnabled = settingsHost != null
            compactHostOsButton.text = resolvedHostOs.shortLabel
            languageToggleButton.text = if (resolvedHostOs == HostOsPreset.AUTO) "中/英设置" else "中/英"
            languageToggleButton.isEnabled = canUseBluetooth && appRegistered && host != null
            connectionDrawerButton.text = if (!hasPermissions || !adapterEnabled || host == null) "连接！" else "连接"
            connectionDrawerButton.background = rounded(
                if (!hasPermissions || !adapterEnabled || host == null) COLOR_INPUT_ACTIVE else COLOR_BUTTON,
                dp(8),
                if (!hasPermissions || !adapterEnabled || host == null) COLOR_INPUT_STROKE else COLOR_BUTTON_STROKE,
            )
            connectionStatusChip.text = connectionChipText(host, appRegistered, hasPermissions, adapterEnabled)
            connectionStatusChip.background = rounded(
                if (host != null) COLOR_INPUT_ACTIVE else COLOR_INFO,
                dp(8),
                if (host != null) COLOR_INPUT_STROKE else COLOR_STROKE,
            )
            hostText.text = buildHostText(host)
            reportText.text = buildReportText()
            trackpadHintText.text = when {
                !appRegistered -> "正在自动准备 HID 会话"
                host == null -> "等待连接主机"
                dragMode -> "正在拖拽 · 滑动手指即可在按住左键的同时移动"
                else -> "触控板已启用 · 单指移动 / 双指滚动 / 轻触点击"
            }
            trackpadHintText.setTextColor(if (host == null) COLOR_TRACKPAD_LABEL else COLOR_TRACKPAD_READY)
        }
    }

    private fun startInputSession() {
        pendingRegister = true
        if (!hasNearbyDevicePermissions()) {
            requestNearbyDevicePermissions()
            return
        }
        if (bluetoothAdapter?.isEnabled != true) {
            pendingRegister = false
            setStatus("蓝牙已关闭。开启蓝牙后将自动准备 HID 会话。")
            return
        }
        if (hidDevice == null) {
            openHidProfile()
            return
        }
        if (!appRegistered) {
            pendingRegister = false
            registerHidApp()
            return
        }
        pendingRegister = false
        if (pendingDiscoverableRequest) {
            requestDiscoverable()
        } else if (skipAutoReconnectOnce) {
            skipAutoReconnectOnce = false
            setStatus("已从连接新 PC 流程返回，正在检查 PC 候选设备。")
        } else {
            attemptAutoReconnect()
        }
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun openHidProfile() {
        if (!hasNearbyDevicePermissions()) return
        val opened = bluetoothAdapter?.getProfileProxy(this, serviceListener, BluetoothProfile.HID_DEVICE) == true
        setStatus(
            if (opened) "正在打开 Android HID 配置文件。"
            else "此设备不支持 Android HID 设备功能。",
        )
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun registerHidApp() {
        val device = hidDevice
        if (device == null) {
            pendingRegister = true
            openHidProfile()
            return
        }
        if (!hasNearbyDevicePermissions()) {
            pendingRegister = true
            requestNearbyDevicePermissions()
            return
        }
        val sdp = BluetoothHidDeviceAppSdpSettings(
            advertisedDeviceName(),
            "Bluetooth HID mouse and keyboard for PhonePad",
            "PhonePad",
            BluetoothHidDevice.SUBCLASS1_COMBO,
            MOUSE_KEYBOARD_DESCRIPTOR,
        )
        val accepted = device.registerApp(sdp, null, null, mainExecutor, hidCallback)
        setStatus(
            if (accepted) "已发送 HID 会话注册请求，正在等待结果。"
            else "HID 会话注册请求被拒绝。设备或制造商策略可能禁用了 HID 设备功能。",
        )
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun stopInputSession(reason: String, closeProfile: Boolean) {
        stopContinuousScroll()
        releaseAllMouseButtons(reason)
        releaseAllKeyboardKeys(reason)
        pendingAutoReconnectAddress = null
        skipAutoReconnectOnce = false
        pendingDiscoverableRequest = false
        clearPendingConnection()
        clearPendingHostSwitch()
        mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
        dragMode = false
        doubleTapDragActive = false
        if (hasNearbyDevicePermissions()) hidDevice?.unregisterApp()
        appRegistered = false
        activeHost = null
        connectionState = BluetoothProfile.STATE_DISCONNECTED
        if (closeProfile) {
            hidDevice?.let { bluetoothAdapter?.closeProfileProxy(BluetoothProfile.HID_DEVICE, it) }
            hidDevice = null
            stopHidForegroundService("input_session_closed")
        }
        if (!closeProfile && ::statusText.isInitialized) {
            setStatus("应用已转入后台，并清理了 HID 会话。")
            refreshControls()
        }
    }

    private fun startHidForegroundService(reason: String) {
        if (hidForegroundServiceRunning) return
        val intent = Intent(this, HidSessionService::class.java)
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                startForegroundService(intent)
            } else {
                startService(intent)
            }
            hidForegroundServiceRunning = true
            Log.d(LOG_TAG, "hid_foreground_service=start reason=$reason")
        } catch (error: RuntimeException) {
            Log.w(LOG_TAG, "Unable to start HID foreground service", error)
        }
    }

    private fun stopHidForegroundService(reason: String) {
        stopService(Intent(this, HidSessionService::class.java))
        if (hidForegroundServiceRunning) {
            Log.d(LOG_TAG, "hid_foreground_service=stop reason=$reason")
        }
        hidForegroundServiceRunning = false
    }

    @SuppressLint("MissingPermission")
    private fun reconcileHidForegroundService(reason: String) {
        val shouldRun = HidForegroundServicePolicy.shouldRun(
            appRegistered = appRegistered,
            connected = hasConnectedHostForForegroundService(),
            connectionPending = connectionState == BluetoothProfile.STATE_CONNECTING ||
                pendingConnectionAddress != null ||
                pendingAutoReconnectAddress != null ||
                pendingHostSwitchAddress != null,
            discoverablePending = pendingDiscoverableRequest || externalBluetoothFlowActive,
        )
        if (shouldRun) {
            startHidForegroundService(reason)
        } else {
            stopHidForegroundService(reason)
        }
    }

    @SuppressLint("MissingPermission")
    private fun hasConnectedHostForForegroundService(): Boolean {
        val active = activeHost
        val hid = hidDevice
        if (!hasNearbyDevicePermissions() || hid == null) {
            return active != null && connectionState == BluetoothProfile.STATE_CONNECTED
        }
        return active?.let { hid.getConnectionState(it) == BluetoothProfile.STATE_CONNECTED } == true ||
            hid.connectedDevices.isNotEmpty()
    }

    private fun pauseInputSession(reason: String) {
        stopContinuousScroll()
        if (dragMode || doubleTapDragActive) {
            releaseAllMouseButtons(reason)
        }
        pendingAutoReconnectAddress = null
        skipAutoReconnectOnce = false
        pendingDiscoverableRequest = false
        clearPendingConnection()
        clearPendingHostSwitch()
        mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
        dragMode = false
        doubleTapDragActive = false
        if (::statusText.isInitialized) {
            setStatus("应用已转入后台，HID 连接将保持。")
            refreshControls()
        }
    }

    private fun requestNearbyDevicePermissions() {
        if (hasNearbyDevicePermissions()) {
            setStatus("所需的蓝牙权限已授予。")
            refreshBondedHosts(showStatus = false)
            startInputSession()
            refreshControls()
            return
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
            requestPermissions(
                arrayOf(
                    Manifest.permission.BLUETOOTH_CONNECT,
                    Manifest.permission.BLUETOOTH_ADVERTISE,
                ),
                NEARBY_DEVICES_REQUEST,
            )
        }
    }

    private fun hasNearbyDevicePermissions(): Boolean {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S) return true
        return checkSelfPermission(Manifest.permission.BLUETOOTH_CONNECT) == PackageManager.PERMISSION_GRANTED &&
            checkSelfPermission(Manifest.permission.BLUETOOTH_ADVERTISE) == PackageManager.PERMISSION_GRANTED
    }

    private fun openBluetoothSettings() {
        externalBluetoothFlowActive = true
        startActivity(Intent(Settings.ACTION_BLUETOOTH_SETTINGS))
    }

    @SuppressLint("MissingPermission")
    private fun requestDiscoverable() {
        pendingDiscoverableRequest = true
        if (!hasNearbyDevicePermissions()) {
            requestNearbyDevicePermissions()
            return
        }
        if (bluetoothAdapter?.isEnabled != true) {
            openBluetoothSettings()
            return
        }
        if (hidDevice == null || !appRegistered) {
            pendingAutoReconnectAddress = null
            mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
            setStatus("正在为连接新 PC 预先准备 HID 会话。")
            startHidForegroundService("discoverable_prepare")
            startInputSession()
            refreshControls()
            return
        }
        startHidForegroundService("discoverable_request")
        val adapter = bluetoothAdapter
        val visibleName = setAdvertisedBluetoothName()
        if (visibleName == null) {
            setStatus("无法将蓝牙名称更改为 PhonePad 格式。PC 上可能会显示为“${adapter?.name ?: "Android"}”名称。")
        }
        val intent = Intent(BluetoothAdapter.ACTION_REQUEST_DISCOVERABLE).apply {
            putExtra(BluetoothAdapter.EXTRA_DISCOVERABLE_DURATION, DISCOVERABLE_SECONDS)
        }
        preDiscoverableBondedAddresses = allBondedAddresses()
        externalBluetoothFlowActive = true
        pendingDiscoverableRequest = false
        startActivity(intent)
        setStatus("请在 PC 的“添加蓝牙设备”页面中搜索 ${visibleName ?: adapter?.name ?: "PhonePad"}。")
    }

    @SuppressLint("MissingPermission")
    private fun handleReturnFromNewPcFlow() {
        if (!hasNearbyDevicePermissions()) return
        val newHost = bluetoothAdapter?.bondedDevices
            ?.filter { it.address !in preDiscoverableBondedAddresses }
            ?.sortedWith(compareByDescending<BluetoothDevice> { it.isLikelyComputerHost() }.thenBy { it.safeSortLabel() })
            ?.firstOrNull()

        if (newHost == null) {
            refreshBondedHosts(showStatus = false)
            reconcileHidForegroundService("new_pc_flow_no_candidate")
            return
        }

        rememberCandidateHost(newHost)
        refreshBondedHosts(showStatus = false)
        val index = bondedHosts.indexOfFirst { it.address == newHost.address }
        if (index >= 0) selectedHostIndex = index
        autoReconnectAttempted = true
        pendingAutoReconnectAddress = null
        mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
        setStatus("已选择新的 PC 候选设备：${newHost.safeLabel()}。 请像 0.1.5 版本一样，点击“连接/切换主机”进行连接。")

        if (!appRegistered || hidDevice == null) startInputSession()
        reconcileHidForegroundService("new_pc_flow_candidate_selected")
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun attemptAutoReconnect() {
        if (autoReconnectAttempted || !hasNearbyDevicePermissions()) return
        val hid = hidDevice ?: return
        if (!appRegistered) return
        autoReconnectAttempted = true

        if (connectedHost() != null) {
            startHidForegroundService("auto_reconnect_already_connected")
            setStatus("已连接到最近使用的 PC。")
            refreshControls()
            return
        }

        refreshBondedHosts(showStatus = false)
        val candidate = autoReconnectCandidate()
        if (candidate == null) {
            setStatus("HID 会话已准备就绪。如果没有已配对的 PC，请点击“连接新 PC”进行配对。")
            reconcileHidForegroundService("auto_reconnect_no_candidate")
            refreshControls()
            return
        }

        val index = bondedHosts.indexOfFirst { it.address == candidate.address }
        if (index >= 0) selectedHostIndex = index

        connectHost(candidate, reason = "auto_reconnect")
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun setAdvertisedBluetoothName(): String? {
        if (!hasNearbyDevicePermissions()) return null
        val adapter = bluetoothAdapter ?: return null
        val targetName = advertisedDeviceName()
        if (adapter.name == targetName) return targetName
        previousBluetoothName = adapter.name
        return if (adapter.setName(targetName)) targetName else null
    }

    @SuppressLint("MissingPermission")
    private fun advertisedDeviceName(): String {
        val currentName = if (hasNearbyDevicePermissions()) bluetoothAdapter?.name?.trim().orEmpty() else ""
        val alias = currentName
            .takeIf { it.isNotBlank() }
            ?.takeUnless { it == ADVERTISED_DEVICE_PREFIX || it.startsWith("$ADVERTISED_DEVICE_PREFIX -") }
            ?: deviceModelAlias()
        return "$ADVERTISED_DEVICE_PREFIX - ${alias.take(MAX_DEVICE_ALIAS_LENGTH)}"
    }

    private fun deviceModelAlias(): String {
        val manufacturer = Build.MANUFACTURER.replaceFirstChar { it.titlecase(Locale.US) }
        return "$manufacturer ${Build.MODEL}".trim().ifBlank { "Android" }
    }

    @SuppressLint("MissingPermission")
    private fun refreshBondedHosts(showStatus: Boolean) {
        val knownHostAddresses = knownHostAddresses()
        val candidateHostAddresses = candidateHostAddresses()
        val selectedAddress = selectedHost()?.address
        val activeAddress = activeHost?.address
        val lastAddress = getSharedPreferences(PREFS_NAME, MODE_PRIVATE).getString(KEY_LAST_HOST_ADDRESS, null)
        val rememberedHostAddresses = knownHostAddresses +
            candidateHostAddresses +
            listOfNotNull(selectedAddress, activeAddress, lastAddress)
        bondedHosts = if (hasNearbyDevicePermissions()) {
            bluetoothAdapter?.bondedDevices
                ?.filter { device ->
                    device.address in rememberedHostAddresses ||
                        device.isLikelyComputerHost() ||
                        device.isLikelyNamedHost()
                }
                ?.sortedBy { it.safeSortLabel() }
                ?: emptyList()
        } else {
            emptyList()
        }
        val preferredAddress = listOfNotNull(selectedAddress, activeAddress, lastAddress)
            .firstOrNull { address -> bondedHosts.any { it.address == address } }
        selectedHostIndex = if (preferredAddress != null) {
            bondedHosts.indexOfFirst { it.address == preferredAddress }
        } else if (selectedHostIndex in bondedHosts.indices) {
            selectedHostIndex
        } else {
            0
        }
        if (showStatus) setStatus("已加载已配对的 PC 候选设备：${bondedHosts.size} 台。")
        refreshControls()
    }

    private fun selectPreviousHost() {
        if (bondedHosts.isEmpty()) return
        selectedHostIndex = (selectedHostIndex - 1 + bondedHosts.size) % bondedHosts.size
        setStatus("切换目标：${selectedHost().safeLabel()}")
        refreshControls()
    }

    private fun selectNextHost() {
        if (bondedHosts.isEmpty()) return
        selectedHostIndex = (selectedHostIndex + 1) % bondedHosts.size
        setStatus("切换目标：${selectedHost().safeLabel()}")
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun connectSelectedHost() {
        if (!hasNearbyDevicePermissions()) {
            requestNearbyDevicePermissions()
            return
        }
        if (!appRegistered || hidDevice == null) {
            setStatus("正在自动准备 HID 会话，请稍后重试。")
            return
        }
        val host = selectedHost()
        if (host == null) {
            refreshBondedHosts(showStatus = false)
            setStatus("没有已配对的 PC 候选设备。请先在 PC 的蓝牙设置中配对 ${advertisedDeviceName()}。")
            return
        }
        connectHost(host, reason = "manual_switch")
        refreshControls()
    }

    private fun clearPendingConnection(address: String? = null) {
        if (address == null || pendingConnectionAddress == address) {
            pendingConnectionAddress = null
            pendingConnectionReason = null
            mainHandler.removeCallbacks(connectionTimeoutRunnable)
        }
    }

    private fun clearPendingHostSwitch(address: String? = null) {
        if (address == null || pendingHostSwitchAddress == address) {
            pendingHostSwitchAddress = null
            pendingHostSwitchReason = null
        }
    }

    @SuppressLint("MissingPermission")
    private fun connectionTimeoutMessage(reason: String, host: BluetoothDevice): String {
        val actionLabel = when (reason) {
            "new_pairing" -> "连接新 PC"
            else -> "连接/切换主机"
        }
        return "$actionLabel 无响应：${host.safeLabel()}。 如果只在 Windows 中删除了设备，请使用“删除 Android 配对”清除手机端的配对记录，然后重新尝试“连接新 PC”。"
    }

    @SuppressLint("MissingPermission")
    private fun attemptPendingHostSwitch() {
        val address = pendingHostSwitchAddress ?: return
        val reason = pendingHostSwitchReason ?: "manual_switch"
        if (!hasNearbyDevicePermissions() || !appRegistered || hidDevice == null) {
            clearPendingHostSwitch(address)
            reconcileHidForegroundService("host_switch_not_ready")
            return
        }
        startHidForegroundService("host_switch_pending")
        refreshBondedHosts(showStatus = false)
        val host = bondedHosts.firstOrNull { it.address == address }
            ?: bluetoothAdapter?.bondedDevices?.firstOrNull { it.address == address }
            ?: run {
                clearPendingHostSwitch(address)
                reconcileHidForegroundService("host_switch_missing_target")
                setStatus("找不到要切换的 PC。请刷新列表，或重新尝试连接新 PC。")
                refreshControls()
                return
            }
        mainHandler.postDelayed({
            clearPendingHostSwitch(address)
            logHostDiagnostic("connect_after_switch_$reason", host)
            connectHost(host, reason)
        }, HOST_SWITCH_CONNECT_DELAY_MS)
    }

    @SuppressLint("MissingPermission")
    private fun connectHost(host: BluetoothDevice, reason: String): Boolean {
        val hid = hidDevice
        if (!hasNearbyDevicePermissions() || hid == null || !appRegistered) return false
        val current = connectedHost()
        if (current?.address == host.address) {
            activeHost = current
            connectionState = BluetoothProfile.STATE_CONNECTED
            clearPendingConnection(host.address)
            startHidForegroundService("connect_already_connected")
            setStatus("该主机已连接：${host.safeLabel()}")
            return true
        }
        if (current != null && current.address != host.address) {
            startHidForegroundService("host_switch_request")
            pendingHostSwitchAddress = host.address
            pendingHostSwitchReason = reason
            pendingAutoReconnectAddress = null
            clearPendingConnection()
            timedOutConnectionAddress = null
            mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
            releaseAllMouseButtons("host_switch")
            releaseAllKeyboardKeys("host_switch")
            logHostDiagnostic("defer_switch_$reason", host)
            val accepted = hid.disconnect(current)
            connectionState = BluetoothProfile.STATE_DISCONNECTING
            if (accepted) {
                setStatus("断开当前主机后切换至：${host.safeLabel()}")
            } else {
                clearPendingHostSwitch(host.address)
                connectionState = BluetoothProfile.STATE_CONNECTED
                setStatus("断开当前主机的请求被拒绝，请重试。")
            }
            refreshControls()
            return accepted
        }
        pendingAutoReconnectAddress = if (reason == "auto_reconnect") host.address else null
        clearPendingConnection()
        clearPendingHostSwitch(host.address)
        timedOutConnectionAddress = null
        mainHandler.removeCallbacks(autoReconnectTimeoutRunnable)
        logHostDiagnostic("connect_request_$reason", host)
        startHidForegroundService("connect_request_$reason")
        val accepted = hid.connect(host)
        if (accepted) {
            activeHost = host
            connectionState = BluetoothProfile.STATE_CONNECTING
            if (reason == "auto_reconnect") {
                mainHandler.postDelayed(autoReconnectTimeoutRunnable, AUTO_RECONNECT_TIMEOUT_MS)
            } else {
                pendingConnectionAddress = host.address
                pendingConnectionReason = reason
                mainHandler.postDelayed(connectionTimeoutRunnable, CONNECTION_TIMEOUT_MS)
            }
            val actionLabel = when (reason) {
                "auto_reconnect" -> "正在尝试自动重新连接最近使用的 PC"
                "new_pairing" -> "正在尝试连接新 PC"
                else -> "已发送连接/切换主机请求"
            }
            setStatus("$actionLabel: ${host.safeLabel()}")
        } else {
            pendingAutoReconnectAddress = null
            clearPendingConnection()
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            val detail = hostDiagnosticSummary(host)
            Log.w(LOG_TAG, "connect request rejected reason=$reason $detail")
            reconcileHidForegroundService("connect_rejected_$reason")
            setStatus("主机连接请求被拒绝。请在日志中检查 Windows/HID 状态。")
        }
        refreshControls()
        return accepted
    }

    @SuppressLint("MissingPermission")
    private fun disconnectActiveHost() {
        if (!hasNearbyDevicePermissions()) return
        val host = connectedHost() ?: activeHost ?: selectedHost()
        if (host == null) {
            setStatus("没有可断开的主机。")
            return
        }
        stopContinuousScroll()
        releaseAllMouseButtons("manual_disconnect")
        releaseAllKeyboardKeys("manual_disconnect")
        clearPendingConnection(host.address)
        clearPendingHostSwitch(host.address)
        if (timedOutConnectionAddress == host.address) timedOutConnectionAddress = null
        val accepted = hidDevice?.disconnect(host) == true
        activeHost = null
        dragMode = false
        connectionState = BluetoothProfile.STATE_DISCONNECTED
        stopHidForegroundService("manual_disconnect")
        setStatus(if (accepted) "已请求断开主机连接。" else "断开主机连接的请求被拒绝。")
        refreshControls()
    }

    @SuppressLint("MissingPermission")
    private fun removeSelectedHostBond() {
        if (!hasNearbyDevicePermissions()) {
            requestNearbyDevicePermissions()
            return
        }
        val host = selectedHost()
        if (host == null) {
            setStatus("没有可删除的 PC 候选设备。")
            return
        }
        stopContinuousScroll()
        if (connectedHost()?.address == host.address) {
            releaseAllMouseButtons("remove_bond")
            releaseAllKeyboardKeys("remove_bond")
            hidDevice?.disconnect(host)
            stopHidForegroundService("remove_bond")
        }
        pendingAutoReconnectAddress = null
        clearPendingConnection(host.address)
        clearPendingHostSwitch(host.address)
        if (timedOutConnectionAddress == host.address) timedOutConnectionAddress = null
        forgetHostRecord(host.address)
        logHostDiagnostic("remove_bond_request", host)
        val accepted = host.removeBondCompat()
        if (accepted) {
            if (activeHost?.address == host.address) activeHost = null
            connectionState = BluetoothProfile.STATE_DISCONNECTED
            setStatus("已请求删除 Android 配对：${host.safeLabel()}。 请同时在 Windows 中删除 PhonePad，然后通过“连接新 PC”重新配对。")
            mainHandler.postDelayed({
                refreshBondedHosts(showStatus = false)
                refreshControls()
            }, BOND_REFRESH_DELAY_MS)
        } else {
            setStatus("删除 Android 配对的请求被拒绝。请在 Android 蓝牙设置中删除 ${host.safeLabel()}，然后重新尝试连接新 PC。")
        }
        refreshBondedHosts(showStatus = false)
        refreshControls()
    }

    private fun handleTrackpadTouch(view: View, event: MotionEvent): Boolean {
        if (event.actionMasked == MotionEvent.ACTION_DOWN && readyHostForInput(showStatus = true) == null) {
            return true
        }
        if (readyHostForInput(showStatus = false) == null) return true

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                lastX = event.x
                lastY = event.y
                gestureDistance = 0f
                gestureDownX = event.x
                gestureDownY = event.y
                gestureMaxNetPx = 0f
                gestureMoveCount = 0
                usingScrollGesture = false
                doubleTapDragActive = shouldStartDoubleTapDrag(event)
                if (doubleTapDragActive) {
                    lastTapUpTime = 0L
                    sendMouseReport(0, 0, LEFT_BUTTON, 0, 0)
                    view.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
                    setStatus("正在进行双击拖拽。松开手指即可结束。")
                }
                view.parent?.requestDisallowInterceptTouchEvent(true)
            }
            MotionEvent.ACTION_POINTER_DOWN -> {
                usingScrollGesture = event.pointerCount >= 2
                lastX = event.x
                lastY = event.y
            }
            MotionEvent.ACTION_MOVE -> {
                val dx = event.x - lastX
                val dy = event.y - lastY
                lastX = event.x
                lastY = event.y
                gestureDistance += abs(dx) + abs(dy)
                gestureMoveCount++
                gestureMaxNetPx = maxOf(
                    gestureMaxNetPx,
                    abs(event.x - gestureDownX) + abs(event.y - gestureDownY),
                )
                if (event.pointerCount >= 2 || usingScrollGesture) {
                    val wheel = (-dy / 11f).roundToInt().coerceIn(-12, 12)
                    if (wheel != 0) sendMouseReport(0, 0, currentButtons(), wheel, 0)
                } else {
                    val moveX = (dx * POINTER_SCALE).roundToInt().coerceIn(-127, 127)
                    val moveY = (dy * POINTER_SCALE).roundToInt().coerceIn(-127, 127)
                    if (moveX != 0 || moveY != 0) {
                        sendMouseReport(moveX, moveY, currentButtons(), 0, 0)
                    }
                }
            }
            MotionEvent.ACTION_UP -> {
                view.parent?.requestDisallowInterceptTouchEvent(false)
                logTapJudge(event, "up")
                if (doubleTapDragActive) {
                    doubleTapDragActive = false
                    releaseAllMouseButtons("double_tap_drag_up")
                } else if (!dragMode && !usingScrollGesture && isTapGesture(event)) {
                    clickMouse(LEFT_BUTTON)
                    lastTapUpTime = event.eventTime
                    lastTapX = event.x
                    lastTapY = event.y
                } else if (dragMode) {
                    sendMouseReport(0, 0, LEFT_BUTTON, 0, 0)
                }
                usingScrollGesture = false
            }
            MotionEvent.ACTION_CANCEL -> {
                view.parent?.requestDisallowInterceptTouchEvent(false)
                logTapJudge(event, "cancel")
                if (doubleTapDragActive) {
                    doubleTapDragActive = false
                    releaseAllMouseButtons("double_tap_drag_cancel")
                } else if (!dragMode) {
                    releaseAllMouseButtons("touch_cancel")
                }
            }
        }
        return true
    }

    // Debug: one line per trackpad touch so a slow-press report can be read back with adb logcat -s PhonePad.
    private fun logTapJudge(event: MotionEvent, kind: String) {
        val density = resources.displayMetrics.density
        val netPx = abs(event.x - gestureDownX) + abs(event.y - gestureDownY)
        val result = when {
            kind == "cancel" -> "cancel"
            doubleTapDragActive -> "double_tap_drag_end"
            dragMode -> "drag_mode"
            usingScrollGesture -> "scroll"
            isTapGesture(event) -> "tap_click"
            else -> "move_no_click"
        }
        Log.d(
            LOG_TAG,
            "tap_judge result=$result ms=${event.eventTime - event.downTime} " +
                "path_dp=${"%.1f".format(gestureDistance / density)} " +
                "net_dp=${"%.1f".format(netPx / density)} " +
                "max_net_dp=${"%.1f".format(maxOf(gestureMaxNetPx, netPx) / density)} " +
                "moves=$gestureMoveCount pointers=${event.pointerCount}",
        )
    }

    private fun isTapGesture(event: MotionEvent): Boolean {
        val density = resources.displayMetrics.density
        val netPx = abs(event.x - gestureDownX) + abs(event.y - gestureDownY)
        return TapPolicy.isTap(
            pathDp = gestureDistance / density,
            netDp = netPx / density,
            durationMs = event.eventTime - event.downTime,
        )
    }

    private fun readyHostForInput(showStatus: Boolean): BluetoothDevice? {
        val host = connectedHost()
        val message = when {
            !hasNearbyDevicePermissions() -> "需要蓝牙权限。"
            !appRegistered -> "正在自动准备 HID 会话。"
            host == null -> "尚未连接主机。请在连接面板中选择已配对的 PC 并连接。"
            else -> null
        }
        if (message != null && showStatus) {
            setStatus(message)
            refreshControls()
        }
        return host
    }

    private fun showConnectionPanel() {
        connectionDrawer.visibility = View.VISIBLE
        registerDrawerBackCallback()
    }

    private fun hideConnectionPanel() {
        connectionDrawer.visibility = View.GONE
        unregisterDrawerBackCallback()
    }

    private fun isConnectionPanelVisible(): Boolean {
        return ::connectionDrawer.isInitialized && connectionDrawer.visibility == View.VISIBLE
    }

    private fun registerDrawerBackCallback() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.TIRAMISU || drawerBackCallbackRegistered) return
        val callback = OnBackInvokedCallback { hideConnectionPanel() }
        drawerBackCallback = callback
        onBackInvokedDispatcher.registerOnBackInvokedCallback(
            OnBackInvokedDispatcher.PRIORITY_DEFAULT,
            callback,
        )
        drawerBackCallbackRegistered = true
    }

    private fun unregisterDrawerBackCallback() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.TIRAMISU || !drawerBackCallbackRegistered) return
        (drawerBackCallback as? OnBackInvokedCallback)?.let {
            onBackInvokedDispatcher.unregisterOnBackInvokedCallback(it)
        }
        drawerBackCallback = null
        drawerBackCallbackRegistered = false
    }

    private fun connectionChipText(
        host: BluetoothDevice?,
        registered: Boolean,
        hasPermissions: Boolean,
        adapterEnabled: Boolean,
    ): String {
        return when {
            !hasPermissions -> "需要权限"
            !adapterEnabled -> "蓝牙已关闭"
            host != null -> "已连接：${host.safeLabel()}"
            registered -> "等待连接"
            else -> "正在准备 HID"
        }
    }

    private fun hostForInputSettings(): BluetoothDevice? {
        return connectedHost() ?: selectedHost() ?: activeHost
    }

    private fun savedHostOsPreset(host: BluetoothDevice?): HostOsPreset {
        val address = host?.address ?: return HostOsPreset.AUTO
        return HostOsPreset.fromStorageValue(
            getSharedPreferences(PREFS_NAME, MODE_PRIVATE).getString(hostOsPresetKey(address), null),
        )
    }

    private fun resolvedHostOsPreset(host: BluetoothDevice?): HostOsPreset {
        return HostInputPolicy.resolvePreset(savedHostOsPreset(host), host.safeLabel())
    }

    private fun hostOsControlText(host: BluetoothDevice?): String {
        val saved = savedHostOsPreset(host)
        val resolved = resolvedHostOsPreset(host)
        return if (saved == HostOsPreset.AUTO && resolved != HostOsPreset.AUTO) {
            "主机操作系统：${resolved.shortLabel}（自动）"
        } else {
            "主机操作系统：${saved.label}"
        }
    }

    private fun cycleHostOsPreset() {
        val host = hostForInputSettings()
        if (host == null) {
            setStatus("没有可保存主机操作系统设置的 PC。请先连接或选择主机。")
            showConnectionPanel()
            return
        }
        val next = savedHostOsPreset(host).nextManualPreset()
        getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .edit()
            .putString(hostOsPresetKey(host.address), next.storageValue)
            .apply()
        setStatus("${host.safeLabel()} 中/英切换设置：${next.label}")
        refreshControls()
    }

    private fun sendLanguageToggle() {
        val host = readyHostForInput(showStatus = true) ?: return
        val preset = resolvedHostOsPreset(host)
        val stroke = HostInputPolicy.languageToggleStroke(preset)
        if (stroke == null) {
            setStatus("请先选择主机操作系统。可以选择 Mac 或 Windows 的中/英切换方式。")
            showConnectionPanel()
            return
        }
        val ok = sendKeyboardStroke(stroke, "language_toggle preset=${preset.storageValue}")
        if (ok) {
            countLanguageToggle(preset)
            trackpadSurface.performHapticFeedback(HapticFeedbackConstants.KEYBOARD_TAP)
            setStatus(languageToggleSentStatus(preset))
        } else {
            setStatus("发送中/英切换按键失败。请检查主机连接。")
        }
        refreshControls()
    }

    private fun countLanguageToggle(preset: HostOsPreset) {
        val prefs = getSharedPreferences(LanguageToggleTally.PREFS_NAME, MODE_PRIVATE)
        val key = LanguageToggleTally.key(LocalDate.now(), preset)
        val count = prefs.getInt(key, 0) + 1
        prefs.edit().putInt(key, count).apply()
        Log.i(LOG_TAG, "language_toggle_count $key=$count")
    }

    private fun languageToggleLines(): List<String> {
        val counts = getSharedPreferences(LanguageToggleTally.PREFS_NAME, MODE_PRIVATE).all
            .mapNotNull { (key, value) -> (value as? Int)?.let { key to it } }
            .toMap()
        return LanguageToggleTally.recentLines(counts, LocalDate.now())
    }

    private fun languageToggleSentStatus(preset: HostOsPreset): String {
        return if (preset == HostOsPreset.MAC) {
            "已发送 Mac 中/英切换按键。如果没有响应，请在 Mac 蓝牙设置中删除 PhonePad，然后通过“连接新 PC”重新配对。"
        } else {
            "已发送 ${preset.shortLabel} 中/英切换按键。"
        }
    }

    @SuppressLint("MissingPermission")
    private fun sendKeyboardStroke(stroke: KeyboardStroke, summary: String): Boolean {
        if (!hasNearbyDevicePermissions()) return recordReport(false, "无权限")
        val device = connectedHost()
        val hid = hidDevice
        if (hid == null || device == null || !appRegistered) return recordReport(false, "无主机")
        val needsModifierLead = stroke.modifier != 0 && stroke.keyUsage != 0
        val ok = sendKeyboardReport(
            device,
            hid,
            stroke.modifier,
            if (needsModifierLead) 0 else stroke.keyUsage,
            if (needsModifierLead) "$summary modifier_down" else summary,
        )
        if (ok) {
            if (needsModifierLead) {
                mainHandler.postDelayed({
                    val chordOk = sendKeyboardReport(device, hid, stroke.modifier, stroke.keyUsage, "$summary key_down")
                    if (chordOk) {
                        mainHandler.postDelayed({ releaseAllKeyboardKeys("keyboard_key_up") }, KEY_RELEASE_DELAY_MS)
                    } else {
                        releaseAllKeyboardKeys("keyboard_key_down_failed")
                    }
                }, KEY_CHORD_STAGE_DELAY_MS)
            } else {
                mainHandler.postDelayed({ releaseAllKeyboardKeys("keyboard_key_up") }, KEY_RELEASE_DELAY_MS)
            }
        }
        return ok
    }

    @SuppressLint("MissingPermission")
    private fun sendKeyboardReport(
        device: BluetoothDevice,
        hid: BluetoothHidDevice,
        modifier: Int,
        keyUsage: Int,
        summary: String,
    ): Boolean {
        if (!hasNearbyDevicePermissions() || !appRegistered || connectedHost()?.address != device.address) {
            return recordReport(false, "无主机")
        }
        val payload = byteArrayOf(
            modifier.coerceIn(0, 255).toByte(),
            0,
            keyUsage.coerceIn(0, 255).toByte(),
            0,
            0,
            0,
            0,
            0,
        )
        val ok = hid.sendReport(device, KEYBOARD_REPORT_ID, payload)
        val reportSummary = "$summary modifier=$modifier key=$keyUsage"
        if (!ok) Log.w(LOG_TAG, "send keyboard report failed host=${device.address} $reportSummary")
        return recordReport(ok, reportSummary)
    }

    private fun toggleDragMode() {
        if (readyHostForInput(showStatus = true) == null) return
        if (dragMode) {
            val ok = releaseAllMouseButtons("drag_off")
            dragMode = false
            setStatus(if (ok) "已关闭拖拽模式。" else "没有可发送按键释放报告的主机。")
        } else {
            doubleTapDragActive = false
            val ok = sendMouseReport(0, 0, LEFT_BUTTON, 0, 0)
            dragMode = ok
            if (ok) trackpadSurface.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
            setStatus(if (ok) "已开启拖拽模式。" else "启动拖拽模式失败。请检查主机连接。")
        }
        refreshControls()
    }

    private fun toggleDoubleTapDrag() {
        doubleTapDragEnabled = !doubleTapDragEnabled
        if (!doubleTapDragEnabled && doubleTapDragActive) {
            doubleTapDragActive = false
            releaseAllMouseButtons("double_tap_drag_disabled")
        }
        getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .edit()
            .putBoolean(KEY_DOUBLE_TAP_DRAG_ENABLED, doubleTapDragEnabled)
            .apply()
        setStatus(if (doubleTapDragEnabled) "已开启双击拖拽。" else "已关闭双击拖拽。")
        refreshControls()
    }

    private fun shouldStartDoubleTapDrag(event: MotionEvent): Boolean {
        if (!doubleTapDragEnabled || dragMode || usingScrollGesture) return false
        if (lastTapUpTime == 0L) return false
        val withinTime = event.eventTime - lastTapUpTime <= DOUBLE_TAP_DRAG_TIMEOUT_MS
        val withinDistance = abs(event.x - lastTapX) + abs(event.y - lastTapY) <= dp(DOUBLE_TAP_DRAG_SLOP_DP)
        return withinTime && withinDistance
    }

    private fun cycleScrollSpeed() {
        scrollSpeedPreset = when (scrollSpeedPreset) {
            SCROLL_SPEED_SLOW -> SCROLL_SPEED_DEFAULT
            SCROLL_SPEED_DEFAULT -> SCROLL_SPEED_FAST
            else -> SCROLL_SPEED_SLOW
        }
        getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .edit()
            .putInt(KEY_SCROLL_SPEED_PRESET, scrollSpeedPreset)
            .apply()
        setStatus("滚动按钮速度：${scrollSpeedLabel()}")
        refreshControls()
    }

    private fun sendSingleScroll(wheel: Int) {
        if (readyHostForInput(showStatus = true) == null) return
        val ok = sendMouseReport(0, 0, currentButtons(), wheel, 0)
        if (ok) {
            trackpadSurface.performHapticFeedback(HapticFeedbackConstants.KEYBOARD_TAP)
        } else {
            setStatus("发送滚动报告失败。请检查主机连接。")
            refreshControls()
        }
    }

    private fun startContinuousScroll(button: Button, initialWheel: Int, repeatWheel: Int): Boolean {
        if (readyHostForInput(showStatus = true) == null) return false
        stopContinuousScroll()
        activeScrollButton = button
        activeScrollWheel = repeatWheel
        val ok = sendMouseReport(0, 0, currentButtons(), initialWheel, 0)
        if (!ok) {
            stopContinuousScroll()
            setStatus("发送滚动报告失败。请检查主机连接。")
            refreshControls()
            return false
        }
        button.performHapticFeedback(HapticFeedbackConstants.KEYBOARD_TAP)
        button.postDelayed(scrollRepeatRunnable, scrollInitialDelayMs())
        return true
    }

    private fun stopContinuousScroll() {
        activeScrollButton?.removeCallbacks(scrollRepeatRunnable)
        activeScrollButton = null
        activeScrollWheel = 0
    }

    private fun clickMouse(button: Int) {
        if (dragMode) {
            setStatus("拖拽模式下不会执行点击，而是保持按住左键。")
            return
        }
        if (readyHostForInput(showStatus = true) == null) return
        val down = sendMouseReport(0, 0, button, 0, 0)
        trackpadSurface.postDelayed({
            val up = releaseAllMouseButtons("click")
            if (down && up) {
                trackpadSurface.performHapticFeedback(HapticFeedbackConstants.KEYBOARD_TAP)
                setStatus("已发送点击报告。")
            } else {
                setStatus("发送点击报告失败。请检查主机连接。")
            }
            refreshControls()
        }, CLICK_RELEASE_DELAY_MS)
    }

    private fun currentButtons(): Int = if (dragMode || doubleTapDragActive) LEFT_BUTTON else 0

    @SuppressLint("MissingPermission")
    private fun sendMouseReport(dx: Int, dy: Int, buttons: Int, wheel: Int, horizontalWheel: Int): Boolean {
        if (!hasNearbyDevicePermissions()) return recordReport(false, "无权限")
        val device = connectedHost()
        val hid = hidDevice
        if (hid == null || device == null || !appRegistered) return recordReport(false, "无主机")
        val payload = byteArrayOf(
            buttons.coerceIn(0, 7).toByte(),
            dx.coerceIn(-127, 127).toByte(),
            dy.coerceIn(-127, 127).toByte(),
            wheel.coerceIn(-127, 127).toByte(),
            horizontalWheel.coerceIn(-127, 127).toByte(),
        )
        val ok = hid.sendReport(device, MOUSE_REPORT_ID, payload)
        val summary = "dx=$dx dy=$dy wheel=$wheel hWheel=$horizontalWheel buttons=$buttons"
        if (!ok) Log.w(LOG_TAG, "send mouse report failed host=${device.address} $summary")
        return recordReport(ok, summary)
    }

    @SuppressLint("MissingPermission")
    private fun releaseAllMouseButtons(reason: String): Boolean {
        val device = connectedHost()
        val hid = hidDevice ?: return false
        if (!hasNearbyDevicePermissions() || device == null || !appRegistered) return false
        val ok = hid.sendReport(device, MOUSE_REPORT_ID, byteArrayOf(0, 0, 0, 0, 0))
        if (!ok) Log.w(LOG_TAG, "release mouse buttons failed host=${device.address} reason=$reason")
        recordReport(ok, "release_all reason=$reason")
        if (!ok && reason != "activity_destroyed") {
            setStatus("发送按键释放报告失败： $reason")
        }
        return ok
    }

    @SuppressLint("MissingPermission")
    private fun releaseAllKeyboardKeys(reason: String): Boolean {
        val device = connectedHost()
        val hid = hidDevice ?: return false
        if (!hasNearbyDevicePermissions() || device == null || !appRegistered) return false
        val ok = hid.sendReport(device, KEYBOARD_REPORT_ID, byteArrayOf(0, 0, 0, 0, 0, 0, 0, 0))
        if (!ok) Log.w(LOG_TAG, "release keyboard keys failed host=${device.address} reason=$reason")
        recordReport(ok, "release_keyboard reason=$reason")
        if (!ok && reason != "activity_destroyed") {
            setStatus("发送键盘释放报告失败： $reason")
        }
        return ok
    }

    private fun recordReport(ok: Boolean, summary: String): Boolean {
        if (ok) sentReportCount++ else failedReportCount++
        lastReportSummary = summary
        if (!ok || sentReportCount % 8 == 0) refreshControls()
        return ok
    }

    @SuppressLint("MissingPermission")
    private fun connectedHost(): BluetoothDevice? {
        if (!hasNearbyDevicePermissions()) return null
        val hid = hidDevice ?: return null
        val current = activeHost
        if (current != null && hid.getConnectionState(current) == BluetoothProfile.STATE_CONNECTED) {
            connectionState = BluetoothProfile.STATE_CONNECTED
            current.rememberSuccessfulHost()
            return current
        }
        val selectedAddress = selectedHost()?.address
        val lastAddress = getSharedPreferences(PREFS_NAME, MODE_PRIVATE).getString(KEY_LAST_HOST_ADDRESS, null)
        val connectedDevices = hid.connectedDevices
        val connected = connectedDevices.firstOrNull { it.address == selectedAddress }
            ?: connectedDevices.firstOrNull { it.address == lastAddress }
            ?: connectedDevices.firstOrNull()
        if (connected != null) {
            activeHost = connected
            connectionState = BluetoothProfile.STATE_CONNECTED
            connected.rememberSuccessfulHost()
        }
        return connected
    }

    private fun selectedHost(): BluetoothDevice? = bondedHosts.getOrNull(selectedHostIndex)

    private fun buildHostText(host: BluetoothDevice?): String {
        val selected = selectedHost()
        return buildString {
            appendLine("当前主机：${host.safeLabel()}")
            appendLine("连接状态：${connectionState.toConnectionLabel()}")
            appendLine("中/英切换：${resolvedHostOsPreset(selected ?: host).label}")
            appendLine("最近使用的 PC：${lastSuccessfulHostName() ?: "无"}")
            appendLine("切换目标：${selected.safeLabel()}")
            append("PC 候选列表：${bondedHosts.size} 台")
        }
    }

    private fun buildReportText(): String {
        return buildString {
            appendLine("发送成功：$sentReportCount")
            appendLine("发送失败：$failedReportCount")
            val toggleLines = languageToggleLines()
            appendLine("中/英切换按键次数（最近 ${LanguageToggleTally.RECENT_DAYS} 天）：${if (toggleLines.isEmpty()) "无" else ""}")
            toggleLines.forEach { appendLine("  $it") }
            append("最近一次：$lastReportSummary")
        }
    }

    private fun setupGuideText(): String {
        return buildString {
            appendLine("1. 授予权限")
            appendLine("2. 等待自动重新连接之前配对的 PC")
            appendLine("3. 如果失败，选择切换目标后连接")
            appendLine("4. 要连接新 PC，请点击“连接新 PC”")
            appendLine("5. 如果只在 Windows 中删除，请同时删除 Android 配对")
            appendLine("6. 在 PC 蓝牙设置中搜索 ${advertisedDeviceName()}")
            appendLine("7. 配对后点击“连接/切换主机”")
            appendLine("8. 如果中/英切换无响应，请在 PC 蓝牙设置中删除 PhonePad 并重新配对")
            append("9. 使用右侧触控板 · 长按滚动按钮")
        }
    }

    private fun loadInputSettings() {
        val prefs = getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
        doubleTapDragEnabled = prefs.getBoolean(KEY_DOUBLE_TAP_DRAG_ENABLED, false)
        scrollSpeedPreset = prefs.getInt(KEY_SCROLL_SPEED_PRESET, SCROLL_SPEED_DEFAULT)
            .coerceIn(SCROLL_SPEED_SLOW, SCROLL_SPEED_FAST)
    }

    private fun scrollSpeedLabel(): String {
        return when (scrollSpeedPreset) {
            SCROLL_SPEED_SLOW -> "慢"
            SCROLL_SPEED_FAST -> "快"
            else -> "默认"
        }
    }

    private fun scrollTapStep(): Int {
        return when (scrollSpeedPreset) {
            SCROLL_SPEED_FAST -> 3
            else -> 2
        }
    }

    private fun scrollRepeatStep(): Int {
        return when (scrollSpeedPreset) {
            SCROLL_SPEED_FAST -> 2
            else -> 1
        }
    }

    private fun scrollInitialDelayMs(): Long {
        return when (scrollSpeedPreset) {
            SCROLL_SPEED_SLOW -> 300L
            SCROLL_SPEED_FAST -> 210L
            else -> 260L
        }
    }

    private fun scrollRepeatIntervalMs(): Long {
        return when (scrollSpeedPreset) {
            SCROLL_SPEED_SLOW -> 175L
            SCROLL_SPEED_FAST -> 90L
            else -> 135L
        }
    }

    private fun knownHostAddresses(): Set<String> {
        return getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .getStringSet(KEY_KNOWN_HOSTS, emptySet())
            ?.toSet()
            ?: emptySet()
    }

    private fun candidateHostAddresses(): Set<String> {
        return getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .getStringSet(KEY_CANDIDATE_HOSTS, emptySet())
            ?.toSet()
            ?: emptySet()
    }

    private fun BluetoothDevice.rememberSuccessfulHost() {
        val knownHosts = knownHostAddresses()
        getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .edit()
            .putStringSet(KEY_KNOWN_HOSTS, knownHosts + address)
            .putString(KEY_LAST_HOST_ADDRESS, address)
            .putString(KEY_LAST_HOST_NAME, safeLabel())
            .putLong(KEY_LAST_HOST_CONNECTED_AT, System.currentTimeMillis())
            .apply()
    }

    private fun rememberCandidateHost(device: BluetoothDevice) {
        val candidates = candidateHostAddresses()
        getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .edit()
            .putStringSet(KEY_CANDIDATE_HOSTS, candidates + device.address)
            .apply()
    }

    private fun forgetHostRecord(address: String) {
        val prefs = getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
        val editor = prefs.edit()
            .putStringSet(KEY_KNOWN_HOSTS, knownHostAddresses() - address)
            .putStringSet(KEY_CANDIDATE_HOSTS, candidateHostAddresses() - address)
            .remove(hostOsPresetKey(address))
        if (prefs.getString(KEY_LAST_HOST_ADDRESS, null) == address) {
            editor
                .remove(KEY_LAST_HOST_ADDRESS)
                .remove(KEY_LAST_HOST_NAME)
                .remove(KEY_LAST_HOST_CONNECTED_AT)
        }
        editor.apply()
    }

    private fun hostOsPresetKey(address: String): String = "$KEY_HOST_OS_PRESET_PREFIX$address"

    @SuppressLint("MissingPermission")
    private fun allBondedAddresses(): Set<String> {
        if (!hasNearbyDevicePermissions()) return emptySet()
        return bluetoothAdapter?.bondedDevices?.mapTo(mutableSetOf()) { it.address } ?: emptySet()
    }

    @SuppressLint("MissingPermission")
    private fun autoReconnectCandidate(): BluetoothDevice? {
        if (!hasNearbyDevicePermissions()) return null
        val bonded = bluetoothAdapter?.bondedDevices.orEmpty()
        val lastAddress = getSharedPreferences(PREFS_NAME, MODE_PRIVATE).getString(KEY_LAST_HOST_ADDRESS, null)
        val lastHost = bonded.firstOrNull { it.address == lastAddress }
        if (lastHost != null) return lastHost
        return bondedHosts.singleOrNull()
    }

    private fun lastSuccessfulHostName(): String? {
        return getSharedPreferences(PREFS_NAME, MODE_PRIVATE)
            .getString(KEY_LAST_HOST_NAME, null)
            ?.takeIf { it.isNotBlank() }
    }

    @SuppressLint("MissingPermission")
    private fun logHostDiagnostic(event: String, device: BluetoothDevice?) {
        Log.d(LOG_TAG, "host_diag event=$event ${hostDiagnosticSummary(device)}")
    }

    @SuppressLint("MissingPermission")
    private fun hostDiagnosticSummary(device: BluetoothDevice?): String {
        if (device == null) return "host=null"
        val hidState = if (hasNearbyDevicePermissions()) {
            hidDevice?.getConnectionState(device)?.toConnectionLabel() ?: "profile_null"
        } else {
            "permission_missing"
        }
        return "name=${device.safeLabel()} address=${device.address} bond=${device.bondState} major=${device.bluetoothClass?.majorDeviceClass} hidState=$hidState selected=${selectedHost()?.address == device.address} known=${device.address in knownHostAddresses()} candidate=${device.address in candidateHostAddresses()} last=${getSharedPreferences(PREFS_NAME, MODE_PRIVATE).getString(KEY_LAST_HOST_ADDRESS, null) == device.address}"
    }

    @SuppressLint("MissingPermission")
    private fun BluetoothDevice.isLikelyComputerHost(): Boolean {
        if (!hasNearbyDevicePermissions()) return false
        return bluetoothClass?.majorDeviceClass == BluetoothClass.Device.Major.COMPUTER
    }

    @SuppressLint("MissingPermission")
    private fun BluetoothDevice.isLikelyNamedHost(): Boolean {
        if (!hasNearbyDevicePermissions()) return false
        val normalized = name.orEmpty().lowercase(Locale.US)
        return normalized.contains("mac") ||
            normalized.contains("windows") ||
            normalized.contains("win11") ||
            normalized.contains("win10") ||
            normalized.contains(" pc") ||
            normalized.endsWith("pc")
    }

    @SuppressLint("MissingPermission")
    private fun BluetoothDevice?.safeLabel(): String {
        if (this == null) return "无"
        return if (hasNearbyDevicePermissions()) {
            name?.takeIf { it.isNotBlank() } ?: address
        } else {
            "需要权限"
        }
    }

    @SuppressLint("MissingPermission")
    private fun BluetoothDevice.safeSortLabel(): String {
        return if (hasNearbyDevicePermissions()) {
            "${name ?: ""} $address"
        } else {
            address
        }
    }

    private fun BluetoothDevice.removeBondCompat(): Boolean {
        return runCatching {
            javaClass.getMethod("removeBond").invoke(this) as? Boolean == true
        }.onFailure {
            Log.w(LOG_TAG, "remove bond failed address=$address", it)
        }.getOrDefault(false)
    }

    private fun Int.toConnectionLabel(): String {
        return when (this) {
            BluetoothProfile.STATE_CONNECTED -> "已连接"
            BluetoothProfile.STATE_CONNECTING -> "连接中"
            BluetoothProfile.STATE_DISCONNECTING -> "正在断开连接"
            else -> "未连接"
        }
    }

    private fun setStatus(message: String) {
        runOnUiThread {
            statusText.text = message
        }
    }

    private fun MotionEvent.isOutside(view: View): Boolean {
        return x < 0f || y < 0f || x > view.width || y > view.height
    }

    private fun sectionLabel(text: String): TextView {
        return TextView(this).apply {
            this.text = text
            textSize = 13f
            setTextColor(COLOR_ACCENT)
            typeface = Typeface.DEFAULT_BOLD
            letterSpacing = 0f
        }
    }

    private fun infoBox(): TextView {
        return TextView(this).apply {
            textSize = 13f
            setTextColor(Color.WHITE)
            setLineSpacing(2f, 1.05f)
            setPadding(dp(12), dp(10), dp(12), dp(10))
            background = rounded(COLOR_INFO, dp(8), COLOR_STROKE)
        }
    }

    private fun statusChip(): TextView {
        return TextView(this).apply {
            textSize = 12f
            setTextColor(Color.WHITE)
            gravity = Gravity.CENTER
            maxLines = 2
            minHeight = dp(40)
            setPadding(dp(10), 0, dp(10), 0)
            background = rounded(COLOR_INFO, dp(8), COLOR_STROKE)
        }
    }

    private fun actionButton(text: String, onClick: () -> Unit): Button {
        return Button(this).apply {
            this.text = text
            textSize = 13f
            isAllCaps = false
            minHeight = dp(44)
            setTextColor(Color.WHITE)
            background = rounded(COLOR_BUTTON, dp(8), COLOR_BUTTON_STROKE)
            setOnClickListener { onClick() }
        }
    }

    @SuppressLint("ClickableViewAccessibility")
    private fun scrollButton(text: String, direction: Int): Button {
        var touchScrollConsumed = false
        val button = actionButton(text) {
            if (touchScrollConsumed) {
                touchScrollConsumed = false
            } else {
                sendSingleScroll(direction * scrollTapStep())
            }
        }
        button.setOnTouchListener { view, event ->
            when (event.actionMasked) {
                MotionEvent.ACTION_DOWN -> {
                    view.isPressed = true
                    touchScrollConsumed = true
                    startContinuousScroll(
                        button,
                        direction * scrollTapStep(),
                        direction * scrollRepeatStep(),
                    )
                    true
                }
                MotionEvent.ACTION_UP -> {
                    stopContinuousScroll()
                    view.isPressed = false
                    view.performClick()
                    true
                }
                MotionEvent.ACTION_CANCEL -> {
                    stopContinuousScroll()
                    view.isPressed = false
                    touchScrollConsumed = false
                    true
                }
                else -> true
            }
        }
        return button
    }

    private fun buttonRow(vararg buttons: Button): LinearLayout {
        return LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
            buttons.forEachIndexed { index, button ->
                addView(
                    button,
                    LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
                        if (index > 0) leftMargin = dp(6)
                    },
                )
            }
        }
    }

    private fun rounded(color: Int, radius: Int, strokeColor: Int): GradientDrawable {
        return GradientDrawable().apply {
            shape = GradientDrawable.RECTANGLE
            setColor(color)
            cornerRadius = radius.toFloat()
            setStroke(dp(1), strokeColor)
        }
    }

    private fun matchWrap(bottom: Int = 0): LinearLayout.LayoutParams {
        return LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT,
            ViewGroup.LayoutParams.WRAP_CONTENT,
        ).apply { bottomMargin = dp(bottom) }
    }

    private fun fixedButtonParams(widthDp: Int, left: Int = 0): LinearLayout.LayoutParams {
        return LinearLayout.LayoutParams(dp(widthDp), ViewGroup.LayoutParams.WRAP_CONTENT).apply {
            if (left > 0) leftMargin = dp(left)
        }
    }

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).roundToInt()

    // 화면 확대(디스플레이 밀도) 설정이 커져도 고정 dp 패널이 화면을 넘지 않도록
    // 실제 화면 폭 대비 상한을 함께 적용한다.
    private fun clampedPanelWidth(preferredDp: Int, maxWidthFraction: Float): Int {
        val metrics = resources.displayMetrics
        val maxPx = (maxOf(metrics.widthPixels, metrics.heightPixels) * maxWidthFraction).roundToInt()
        return minOf(dp(preferredDp), maxPx)
    }

    companion object {
        private const val NEARBY_DEVICES_REQUEST = 4028
        private const val MOUSE_REPORT_ID = 1
        private const val KEYBOARD_REPORT_ID = 2
        private const val LEFT_BUTTON = 1
        private const val RIGHT_BUTTON = 2
        private const val POINTER_SCALE = 1.55f
        private const val DISCOVERABLE_SECONDS = 300
        private const val CLICK_RELEASE_DELAY_MS = 35L
        private const val KEY_CHORD_STAGE_DELAY_MS = 30L
        private const val KEY_RELEASE_DELAY_MS = 45L
        private const val SCROLL_UP = 1
        private const val SCROLL_DOWN = -1
        private const val SCROLL_SPEED_SLOW = 0
        private const val SCROLL_SPEED_DEFAULT = 1
        private const val SCROLL_SPEED_FAST = 2
        private const val DOUBLE_TAP_DRAG_TIMEOUT_MS = 320L
        private const val DOUBLE_TAP_DRAG_SLOP_DP = 18
        private const val SESSION_STOP_GRACE_MS = 1200L
        private const val EXTERNAL_FLOW_STOP_GRACE_MS = 330000L
        private const val NEW_PAIRING_SCAN_DELAY_MS = 900L
        private const val HOST_SWITCH_CONNECT_DELAY_MS = 300L
        private const val BOND_REFRESH_DELAY_MS = 900L
        private const val AUTO_RECONNECT_TIMEOUT_MS = 4500L
        private const val CONNECTION_TIMEOUT_MS = 12000L
        private const val MAX_DEVICE_ALIAS_LENGTH = 32
        private const val PREFS_NAME = "phonepad"
        private const val KEY_KNOWN_HOSTS = "known_hosts"
        private const val KEY_CANDIDATE_HOSTS = "candidate_hosts"
        private const val KEY_LAST_HOST_ADDRESS = "last_host_address"
        private const val KEY_LAST_HOST_NAME = "last_host_name"
        private const val KEY_LAST_HOST_CONNECTED_AT = "last_host_connected_at"
        private const val KEY_DOUBLE_TAP_DRAG_ENABLED = "double_tap_drag_enabled"
        private const val KEY_SCROLL_SPEED_PRESET = "scroll_speed_preset"
        private const val KEY_HOST_OS_PRESET_PREFIX = "host_os_preset_"
        private const val LOG_TAG = "PhonePad"
        private const val ADVERTISED_DEVICE_PREFIX = "PhonePad"

        private val COLOR_BACKGROUND = Color.rgb(10, 12, 15)
        private val COLOR_DRAWER_SCRIM = Color.argb(184, 0, 0, 0)
        private val COLOR_PANEL = Color.rgb(28, 32, 39)
        private val COLOR_PANEL_ALT = Color.rgb(23, 27, 34)
        private val COLOR_INFO = Color.rgb(35, 41, 50)
        private val COLOR_STROKE = Color.rgb(72, 83, 100)
        private val COLOR_TRACKPAD = Color.rgb(15, 19, 25)
        private val COLOR_TRACKPAD_STROKE = Color.rgb(94, 111, 134)
        private val COLOR_TRACKPAD_LABEL = Color.rgb(136, 149, 169)
        private val COLOR_TRACKPAD_READY = Color.rgb(223, 232, 244)
        private val COLOR_MUTED = Color.rgb(166, 177, 194)
        private val COLOR_ACCENT = Color.rgb(132, 189, 177)
        private val COLOR_BUTTON = Color.rgb(46, 55, 68)
        private val COLOR_BUTTON_STROKE = Color.rgb(96, 112, 134)
        private val COLOR_DRAG_ACTIVE = Color.rgb(169, 57, 68)
        private val COLOR_DRAG_STROKE = Color.rgb(236, 118, 130)
        private val COLOR_INPUT_ACTIVE = Color.rgb(58, 106, 92)
        private val COLOR_INPUT_STROKE = Color.rgb(132, 207, 178)

        private val MOUSE_KEYBOARD_DESCRIPTOR = intArrayOf(
            0x05, 0x01,
            0x09, 0x02,
            0xA1, 0x01,
            0x85, MOUSE_REPORT_ID,
            0x09, 0x01,
            0xA1, 0x00,
            0x05, 0x09,
            0x19, 0x01,
            0x29, 0x03,
            0x15, 0x00,
            0x25, 0x01,
            0x95, 0x03,
            0x75, 0x01,
            0x81, 0x02,
            0x95, 0x01,
            0x75, 0x05,
            0x81, 0x03,
            0x05, 0x01,
            0x09, 0x30,
            0x09, 0x31,
            0x09, 0x38,
            0x15, 0x81,
            0x25, 0x7F,
            0x75, 0x08,
            0x95, 0x03,
            0x81, 0x06,
            0x05, 0x0C,
            0x0A, 0x38, 0x02,
            0x15, 0x81,
            0x25, 0x7F,
            0x75, 0x08,
            0x95, 0x01,
            0x81, 0x06,
            0xC0,
            0xC0,
            0x05, 0x01,
            0x09, 0x06,
            0xA1, 0x01,
            0x85, KEYBOARD_REPORT_ID,
            0x05, 0x07,
            0x19, 0xE0,
            0x29, 0xE7,
            0x15, 0x00,
            0x25, 0x01,
            0x75, 0x01,
            0x95, 0x08,
            0x81, 0x02,
            0x95, 0x01,
            0x75, 0x08,
            0x81, 0x03,
            0x95, 0x06,
            0x75, 0x08,
            0x15, 0x00,
            0x26, 0xFF, 0x00,
            0x05, 0x07,
            0x19, 0x00,
            0x2A, 0xFF, 0x00,
            0x81, 0x00,
            0xC0,
        ).map { it.toByte() }.toByteArray()
    }
}
