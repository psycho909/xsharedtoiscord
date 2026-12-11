// ==UserScript==
// @name         X Share to Discord
// @namespace    https://github.com/psycho909/xsharedtoiscord
// @version      1.0.2
// @description  在 X (Twitter) 原生互動列新增多顆自訂分享按鈕，一鍵推送至指定 Discord 頻道與討論串，支援跨電腦雲端自動同步。
// @author       psycho909
// @match        https://x.com/*
// @match        https://twitter.com/*
// @homepageURL  https://github.com/psycho909/xsharedtoiscord
// @supportURL   https://github.com/psycho909/xsharedtoiscord/issues
// @updateURL    https://raw.githubusercontent.com/psycho909/xsharedtoiscord/main/x-share-to-discord.user.js
// @downloadURL  https://raw.githubusercontent.com/psycho909/xsharedtoiscord/main/x-share-to-discord.user.js
// @connect      discord.com
// @connect      discordapp.com
// @connect      api.github.com
// @connect      raw.githubusercontent.com
// @grant        GM_xmlhttpRequest
// @grant        GM_setValue
// @grant        GM_getValue
// @grant        GM_addValueChangeListener
// @grant        GM_registerMenuCommand
// @grant        GM_info
// @run-at       document-idle
// ==/UserScript==

/*
 * X Share to Discord
 * ---------------------------------------------------------------------------
 * 資安說明：本檔案公開於 GitHub，原始碼中不含任何 Webhook URL、Thread ID 或 Token。
 * 所有機敏資料僅存在使用者本機（GM storage）與使用者自己的私密 Gist（可選 AES-GCM 加密）。
 * 所有 UI 一律以 createElement / textContent 建構，不使用 innerHTML，
 * 以避免推文內容、Discord / GitHub 回應等外部資料造成 XSS，並相容 Trusted Types。
 */
(function () {
  'use strict';

  // 僅在頂層視窗執行，避免在 X 內嵌 iframe 中重複注入
  if (typeof window !== 'undefined' && window.top !== window.self) return;

  /* =========================================================================
   * 模組 0：常數與全域狀態
   * ========================================================================= */
  const REPO_URL = 'https://github.com/psycho909/xsharedtoiscord';
  const ISSUES_URL = REPO_URL + '/issues';
  const UPDATE_URL = 'https://raw.githubusercontent.com/psycho909/xsharedtoiscord/main/x-share-to-discord.user.js';
  const DOWNLOAD_URL = UPDATE_URL;
  const GITHUB_API = 'https://api.github.com';
  const TOKEN_CREATE_URL = 'https://github.com/settings/tokens/new?scopes=gist&description=X%20Share%20to%20Discord%20Sync';
  const LOCAL_VERSION =
    (typeof GM_info !== 'undefined' && GM_info && GM_info.script && GM_info.script.version) || '0.0.0';

  const KEY = Object.freeze({
    CONFIG: 'x2dc_config',
    SYNC: 'x2dc_sync_auth',
    HISTORY: 'x2dc_history',
    UPDATE: 'x2dc_update_state',
    PULL_AT: 'x2dc_sync_pull_at',
  });
  const SESSION_DISMISS_KEY = 'x2dc_update_dismissed';
  const GIST_FILE = 'x2dc-sync.json';
  const SYNC_CODE_PREFIX = 'x2dc_sync_v1:';

  const UPDATE_CHECK_INTERVAL = 30 * 60 * 1000; // 自動檢查更新：每 30 分鐘最多 1 次
  const SYNC_PULL_INTERVAL = 3 * 60 * 1000; // 自動拉取雲端設定：3 分鐘節流
  const HISTORY_LIMIT = 1000;
  const DISCORD_CONTENT_LIMIT = 2000;
  const EMBED_DESC_LIMIT = 4000;
  const EMBED_AUTHOR_LIMIT = 256;
  const RETRY_FALLBACK_MS = 1500;
  const RETRY_MAX_WAIT_MS = 15000; // 429 要求等待超過此值時不自動重試，直接回報
  const PBKDF2_ITERATIONS = 100000;
  const DEFAULT_ACCENT = '#5865F2';
  const DEFAULT_TEMPLATE = '{fx_url}';

  const TEMPLATE_VARS = [
    { key: 'fx_url', label: 'FixupX 連結（多圖／影片預覽）' },
    { key: 'vx_url', label: 'vxTwitter 連結' },
    { key: 'url', label: '原始 X 連結' },
    { key: 'author_name', label: '推主名稱' },
    { key: 'author_handle', label: '推主帳號（含 @）' },
    { key: 'text', label: '推文內文' },
    { key: 'id', label: '推文 ID' },
  ];

  const state = {
    config: null,
    historyArr: [],
    history: new Set(),
    inflight: new Set(), // 發送中的 "{tweetId}:{buttonId}"
    renderRev: 1, // 設定或歷史變更時遞增，觸發按鈕重繪
    latestVersion: '',
    updateToast: null,
    scanCount: 0,
    lastError: '',
    syncStatus: { level: 'idle', message: '尚未同步', at: 0 },
  };

  /* =========================================================================
   * 模組 1：通用工具
   * ========================================================================= */
  const str = (v) => (typeof v === 'string' ? v : v == null ? '' : String(v));
  const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
  const deepClone = (o) => JSON.parse(JSON.stringify(o));

  function uid(prefix) {
    return `${prefix || 'id'}_${Date.now().toString(36)}${Math.random().toString(36).slice(2, 8)}`;
  }

  function safeJsonParse(text, fallback = null) {
    try {
      return JSON.parse(text);
    } catch (e) {
      return fallback;
    }
  }

  /** 以 UTF-16 長度（Discord 計數的保守上界）截斷字串，不切斷代理對，必要時補上省略符號 */
  function truncateToLength(input, max, ellipsis = '…') {
    const s = str(input);
    if (s.length <= max) return s;
    if (max <= 0) return '';
    const budget = max - ellipsis.length;
    if (budget <= 0) return ellipsis.slice(0, max);
    let out = '';
    for (const ch of s) {
      if (out.length + ch.length > budget) break;
      out += ch;
    }
    return out + ellipsis;
  }

  function formatDateTime(ts) {
    if (!ts) return '從未';
    try {
      return new Date(ts).toLocaleString('zh-TW', { hour12: false });
    } catch (e) {
      return new Date(ts).toISOString();
    }
  }

  /* ---------- Base64（以位元組迴圈處理，避免 btoa 處理 Unicode 或大陣列展開出錯） ---------- */
  function bytesToBase64(bytes) {
    const arr = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
    let bin = '';
    const CHUNK = 0x8000;
    for (let i = 0; i < arr.length; i += CHUNK) {
      bin += String.fromCharCode.apply(null, arr.subarray(i, i + CHUNK));
    }
    return btoa(bin);
  }

  function base64ToBytes(b64) {
    const bin = atob(str(b64).replace(/\s+/g, ''));
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  const utf8ToBase64 = (s) => bytesToBase64(new TextEncoder().encode(str(s)));
  const base64ToUtf8 = (b64) => new TextDecoder().decode(base64ToBytes(b64));

  /* ---------- 語意化版本比對 ---------- */
  function parseSemver(v) {
    const m = str(v)
      .trim()
      .replace(/^v/i, '')
      .match(/^(\d+)(?:\.(\d+))?(?:\.(\d+))?(?:-([0-9A-Za-z.-]+))?/);
    if (!m) return null;
    return { major: +m[1], minor: +(m[2] || 0), patch: +(m[3] || 0), pre: m[4] || '' };
  }

  function comparePrerelease(a, b) {
    const pa = a.split('.');
    const pb = b.split('.');
    const len = Math.max(pa.length, pb.length);
    for (let i = 0; i < len; i++) {
      if (pa[i] === undefined) return -1;
      if (pb[i] === undefined) return 1;
      const na = /^\d+$/.test(pa[i]);
      const nb = /^\d+$/.test(pb[i]);
      if (na && nb) {
        const d = Number(pa[i]) - Number(pb[i]);
        if (d !== 0) return d > 0 ? 1 : -1;
      } else if (na !== nb) {
        return na ? -1 : 1; // 數字識別字優先序較低
      } else if (pa[i] !== pb[i]) {
        return pa[i] > pb[i] ? 1 : -1;
      }
    }
    return 0;
  }

  /** a > b 回傳 1、a < b 回傳 -1、相等或無法解析回傳 0 */
  function compareSemver(a, b) {
    const A = parseSemver(a);
    const B = parseSemver(b);
    if (!A || !B) return 0;
    for (const k of ['major', 'minor', 'patch']) {
      if (A[k] !== B[k]) return A[k] > B[k] ? 1 : -1;
    }
    if (A.pre === B.pre) return 0;
    if (!A.pre) return 1;
    if (!B.pre) return -1;
    return comparePrerelease(A.pre, B.pre);
  }

  /* ---------- 顏色 ---------- */
  function normalizeHex(v, fallback = DEFAULT_ACCENT) {
    let s = str(v).trim();
    if (s && s[0] !== '#') s = '#' + s;
    if (/^#[0-9a-fA-F]{3}$/.test(s)) {
      s = '#' + s.slice(1).split('').map((c) => c + c).join('');
    }
    return /^#[0-9a-fA-F]{6}$/.test(s) ? s.toUpperCase() : fallback;
  }

  const isHexColor = (v) => /^#?(?:[0-9a-fA-F]{3}|[0-9a-fA-F]{6})$/.test(str(v).trim());

  function hexToRgba(hex, alpha) {
    const n = parseInt(normalizeHex(hex).slice(1), 16);
    return `rgba(${(n >> 16) & 255}, ${(n >> 8) & 255}, ${n & 255}, ${alpha})`;
  }

  /* =========================================================================
   * 模組 2：油猴 API 安全包裝
   * ========================================================================= */
  function gmGet(key, fallback) {
    try {
      if (typeof GM_getValue !== 'function') return fallback;
      const v = GM_getValue(key, fallback);
      return v === undefined ? fallback : v;
    } catch (err) {
      console.warn('[X2DC] GM_getValue 失敗', key, err);
      return fallback;
    }
  }

  function gmSet(key, value) {
    try {
      if (typeof GM_setValue === 'function') GM_setValue(key, value);
    } catch (err) {
      console.error('[X2DC] GM_setValue 失敗', key, err);
      throw new Error('無法寫入油猴儲存空間：' + (err && err.message ? err.message : err));
    }
  }

  function parseResponseHeaders(raw) {
    const map = {};
    str(raw)
      .split(/\r?\n/)
      .forEach((line) => {
        const idx = line.indexOf(':');
        if (idx > 0) map[line.slice(0, idx).trim().toLowerCase()] = line.slice(idx + 1).trim();
      });
    return map;
  }

  /** Promise 化的 GM_xmlhttpRequest；HTTP 錯誤碼一律 resolve，由呼叫端判斷；僅網路層錯誤 reject */
  function gmRequest({ method = 'GET', url, headers = {}, data, timeout = 20000, nocache = false }) {
    return new Promise((resolve, reject) => {
      if (typeof GM_xmlhttpRequest !== 'function') {
        reject(new Error('GM_xmlhttpRequest 無法使用，請確認腳本權限'));
        return;
      }
      try {
        GM_xmlhttpRequest({
          method,
          url,
          headers,
          data,
          timeout,
          nocache,
          anonymous: true, // 不夾帶目標網站 Cookie
          onload: (r) =>
            resolve({
              status: r.status,
              text: typeof r.responseText === 'string' ? r.responseText : '',
              headers: parseResponseHeaders(r.responseHeaders),
            }),
          onerror: (r) =>
            reject(new Error(`網路錯誤${r && r.error ? '：' + r.error : '（請確認網路或油猴是否允許此連線）'}`)),
          ontimeout: () => reject(new Error('請求逾時')),
          onabort: () => reject(new Error('請求已中止')),
        });
      } catch (err) {
        reject(err);
      }
    });
  }

  /* =========================================================================
   * 模組 3：設定資料結構、驗證與儲存
   * ========================================================================= */
  function isValidWebhookUrl(v) {
    let u;
    try {
      u = new URL(str(v).trim());
    } catch (e) {
      return false;
    }
    if (u.protocol !== 'https:' || u.port || u.username || u.password) return false;
    if (!/^(?:(?:ptb|canary)\.)?(?:discord|discordapp)\.com$/i.test(u.hostname)) return false;
    return /^\/api(?:\/v\d+)?\/webhooks\/\d{5,25}\/[A-Za-z0-9_-]{10,}\/?$/.test(u.pathname);
  }

  const isValidThreadId = (v) => {
    const s = str(v).trim();
    return s === '' || /^\d{5,25}$/.test(s);
  };

  function validateDestination(d) {
    const errors = {};
    if (!str(d.name).trim()) errors.name = '請輸入顯示名稱';
    if (!str(d.webhookUrl).trim()) errors.webhookUrl = '請輸入 Webhook 網址';
    else if (!isValidWebhookUrl(d.webhookUrl))
      errors.webhookUrl = 'Webhook 網址格式錯誤（須為 https://discord.com/api/webhooks/… 或 discordapp.com）';
    if (!isValidThreadId(d.threadId)) errors.threadId = '討論串 ID 必須是純數字';
    return errors;
  }

  function validateButton(b) {
    const errors = {};
    if (!str(b.icon).trim() && !str(b.label).trim()) errors.icon = '圖示與文字至少需填寫一項';
    if (!isHexColor(b.accentColor)) errors.accentColor = '顏色須為 HEX 格式（如 #5865F2）';
    // embed 模式的模板僅作為卡片上方訊息，可留空；link 模式必須有內容
    if (b.shareStyle !== 'embed' && !str(b.messageTemplate).trim()) errors.messageTemplate = 'link 模式的訊息模板不可為空';
    return errors;
  }

  function createButton(order) {
    return {
      id: uid('btn'),
      enabled: true,
      icon: '📌',
      label: '分享',
      iconOnly: true,
      accentColor: DEFAULT_ACCENT,
      destinationIds: [],
      shareStyle: 'link',
      messageTemplate: DEFAULT_TEMPLATE,
      order: order || 0,
    };
  }

  function defaultConfig() {
    return {
      updatedAt: 0,
      destinations: [],
      buttons: [Object.assign(createButton(0), { id: 'btn_default' })],
    };
  }

  function normalizeDestination(d) {
    return {
      id: str(d.id),
      name: truncateToLength(str(d.name), 100, ''),
      webhookUrl: str(d.webhookUrl).trim(),
      threadId: str(d.threadId).trim(),
    };
  }

  function normalizeButton(b, index, destIds) {
    const order = Number(b.order);
    return {
      id: str(b.id),
      enabled: b.enabled !== false,
      icon: truncateToLength(str(b.icon), 16, ''),
      label: truncateToLength(str(b.label), 40, ''),
      iconOnly: b.iconOnly !== false,
      accentColor: normalizeHex(b.accentColor),
      destinationIds: Array.isArray(b.destinationIds)
        ? [...new Set(b.destinationIds.map(str).filter((id) => destIds.has(id)))]
        : [],
      shareStyle: b.shareStyle === 'embed' ? 'embed' : 'link',
      messageTemplate: typeof b.messageTemplate === 'string' ? b.messageTemplate.slice(0, 4000) : DEFAULT_TEMPLATE,
      order: Number.isFinite(order) ? order : index,
    };
  }

  /** 將任意來源（本機、雲端、匯入）的資料正規化為合法 AppConfig */
  function normalizeConfig(raw) {
    if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return defaultConfig();
    const destinations = [];
    const seenDest = new Set();
    (Array.isArray(raw.destinations) ? raw.destinations : []).forEach((d) => {
      if (!d || typeof d !== 'object') return;
      const nd = normalizeDestination(d);
      if (!nd.id || seenDest.has(nd.id)) nd.id = uid('dst');
      seenDest.add(nd.id);
      destinations.push(nd);
    });
    const destIds = new Set(destinations.map((d) => d.id));

    let buttons = [];
    if (Array.isArray(raw.buttons)) {
      const seenBtn = new Set();
      raw.buttons.forEach((b, i) => {
        if (!b || typeof b !== 'object') return;
        const nb = normalizeButton(b, i, destIds);
        if (!nb.id || seenBtn.has(nb.id)) nb.id = uid('btn');
        seenBtn.add(nb.id);
        buttons.push(nb);
      });
    } else {
      buttons = defaultConfig().buttons;
    }
    buttons.sort((a, b) => a.order - b.order).forEach((b, i) => (b.order = i));

    const updatedAt = Number(raw.updatedAt);
    return {
      updatedAt: Number.isFinite(updatedAt) && updatedAt > 0 ? updatedAt : 0,
      destinations,
      buttons,
    };
  }

  function loadConfig() {
    const raw = gmGet(KEY.CONFIG, null);
    return raw ? normalizeConfig(raw) : defaultConfig();
  }

  /** 使用者主動儲存：更新時間戳、寫入本機，並在啟用同步時背景推送 */
  function saveConfigFromUser(nextConfig) {
    const cfg = normalizeConfig(deepClone(nextConfig));
    cfg.updatedAt = Date.now();
    gmSet(KEY.CONFIG, cfg);
    applyConfig(cfg);
    const auth = loadAuth();
    if (auth.enabled && auth.githubToken && auth.gistId) {
      syncPush({ silent: true }).catch((err) =>
        toast(`☁️ 設定已存於本機，但自動推送雲端失敗：${err.message}`, { type: 'warn', duration: 8000 })
      );
    }
    return cfg;
  }

  /** 來自雲端拉取：保留遠端時間戳，且絕不觸發推送（避免跨機器乒乓循環） */
  function writeConfigFromSync(cfg) {
    const normalized = normalizeConfig(cfg);
    normalized.updatedAt = Number(cfg.updatedAt) || normalized.updatedAt;
    gmSet(KEY.CONFIG, normalized);
    applyConfig(normalized);
  }

  /* ---------- 同步憑證 ---------- */
  function loadAuth() {
    const raw = gmGet(KEY.SYNC, null) || {};
    return {
      enabled: raw.enabled === true,
      githubToken: str(raw.githubToken).trim(),
      gistId: str(raw.gistId).trim(),
      passphrase: str(raw.passphrase),
      lastSyncedAt: Number(raw.lastSyncedAt) || 0,
    };
  }

  function saveAuth(partial) {
    const next = Object.assign(loadAuth(), partial);
    gmSet(KEY.SYNC, next);
    refreshSyncPanel();
    return next;
  }

  /* ---------- 已發送歷史 ---------- */
  function loadHistory() {
    const arr = gmGet(KEY.HISTORY, []);
    return Array.isArray(arr) ? arr.filter((x) => typeof x === 'string').slice(-HISTORY_LIMIT) : [];
  }

  function setHistoryState(arr) {
    state.historyArr = arr;
    state.history = new Set(arr);
  }

  function addHistory(keys) {
    const fresh = loadHistory().filter((k) => !keys.includes(k)); // 以儲存區最新值合併，避免覆蓋其他分頁的紀錄
    fresh.push(...keys);
    const trimmed = fresh.slice(-HISTORY_LIMIT); // FIFO
    gmSet(KEY.HISTORY, trimmed);
    setHistoryState(trimmed);
    onHistoryChanged();
  }

  function clearHistory() {
    gmSet(KEY.HISTORY, []);
    setHistoryState([]);
    onHistoryChanged();
  }

  /* =========================================================================
   * 模組 4：訊息模板與 Discord Payload 組裝
   * ========================================================================= */
  function buildTemplateVars(tweet) {
    const user = str(tweet.user);
    const id = str(tweet.id);
    return {
      fx_url: `https://fixupx.com/${user}/status/${id}`,
      vx_url: `https://vxtwitter.com/${user}/status/${id}`,
      url: `https://x.com/${user}/status/${id}`,
      author_name: str(tweet.authorName),
      author_handle: str(tweet.authorHandle) || (user ? '@' + user : ''),
      text: str(tweet.text),
      id,
    };
  }

  /** 單次替換：變數值中即使含有 {text} 之類字樣也不會被二次展開 */
  function renderTemplate(template, vars) {
    return str(template).replace(/\{([a-z_]+)\}/g, (match, key) =>
      Object.prototype.hasOwnProperty.call(vars, key) ? str(vars[key]) : match
    );
  }

  /** 渲染並確保不超過上限：優先截斷 {text}，保護連結完整 */
  function renderWithinLimit(template, vars, limit) {
    const full = renderTemplate(template, vars);
    if (full.length <= limit) return full;
    const occurrences = (str(template).match(/\{text\}/g) || []).length;
    if (occurrences > 0) {
      const withoutText = renderTemplate(template, Object.assign({}, vars, { text: '' }));
      const perSlot = Math.floor((limit - withoutText.length) / occurrences);
      if (perSlot > 0) {
        const out = renderTemplate(
          template,
          Object.assign({}, vars, { text: truncateToLength(vars.text, perSlot) })
        );
        if (out.length <= limit) return out;
      }
      if (withoutText.length <= limit) return withoutText;
      return truncateToLength(withoutText, limit);
    }
    return truncateToLength(full, limit);
  }

  function buildPayload(button, tweet) {
    const vars = buildTemplateVars(tweet);
    const base = { allowed_mentions: { parse: [] } }; // 防止推文中的 @everyone / @here 誤觸提及
    if (button.shareStyle === 'embed') {
      const content = renderWithinLimit(button.messageTemplate, vars, DISCORD_CONTENT_LIMIT).trim();
      const authorLabel = `${vars.author_name || str(tweet.user)} (${vars.author_handle})`;
      const embed = {
        author: { name: truncateToLength(authorLabel, EMBED_AUTHOR_LIMIT), url: vars.url },
        url: vars.url,
        color: parseInt(normalizeHex(button.accentColor).slice(1), 16),
        footer: { text: 'X (Twitter)' },
      };
      if (tweet.avatarUrl) embed.author.icon_url = tweet.avatarUrl;
      const desc = truncateToLength(vars.text, EMBED_DESC_LIMIT);
      if (desc) embed.description = desc;
      if (tweet.imageUrl) embed.image = { url: tweet.imageUrl };
      if (tweet.isoTime && !Number.isNaN(Date.parse(tweet.isoTime))) embed.timestamp = tweet.isoTime;
      return Object.assign(base, { content, embeds: [embed] });
    }
    let content = renderWithinLimit(button.messageTemplate, vars, DISCORD_CONTENT_LIMIT).trim();
    if (!content) content = vars.fx_url; // Discord 不接受空訊息
    return Object.assign(base, { content });
  }

  /* =========================================================================
   * 模組 5：Discord Webhook 發送（含 429 重試）
   * ========================================================================= */
  function parseRetryAfterMs(res) {
    const json = safeJsonParse(res.text);
    if (json && Number.isFinite(Number(json.retry_after)) && Number(json.retry_after) >= 0) {
      const v = Number(json.retry_after);
      // API v8+ 為秒（可為浮點數，如 1.2）；舊版 v6 為毫秒整數，超過 60 視為毫秒
      return Math.ceil(v > 60 ? v : v * 1000) + 100;
    }
    const hdr = res.headers || {};
    for (const name of ['x-ratelimit-reset-after', 'retry-after']) {
      const sec = parseFloat(hdr[name]);
      if (Number.isFinite(sec) && sec >= 0) return Math.ceil(sec * 1000) + 100;
    }
    return RETRY_FALLBACK_MS;
  }

  function describeDiscordError(res) {
    if (!res.status) return '網路錯誤或請求被封鎖（請確認油猴已允許連線 discord.com）';
    const json = safeJsonParse(res.text);
    if (json && json.message) {
      return `${json.message}${json.code ? `（code ${json.code}）` : ''}`;
    }
    const text = str(res.text).replace(/\s+/g, ' ').trim();
    return text ? truncateToLength(text, 120) : `HTTP ${res.status}`;
  }

  async function postWebhook(dest, payload) {
    let target;
    try {
      target = new URL(str(dest.webhookUrl).trim());
    } catch (e) {
      return { ok: false, status: 0, message: 'Webhook 網址無效' };
    }
    target.searchParams.set('wait', 'true');
    const threadId = str(dest.threadId).trim();
    if (threadId) target.searchParams.set('thread_id', threadId);
    const body = JSON.stringify(payload);

    for (let attempt = 0; attempt < 2; attempt++) {
      let res;
      try {
        res = await gmRequest({
          method: 'POST',
          url: target.toString(),
          headers: { 'Content-Type': 'application/json' },
          data: body,
          timeout: 20000,
        });
      } catch (err) {
        return { ok: false, status: 0, message: err.message || '網路錯誤' };
      }
      if (res.status >= 200 && res.status < 300) return { ok: true, status: res.status, message: '' };
      if (res.status === 429 && attempt === 0) {
        const wait = parseRetryAfterMs(res);
        if (wait <= RETRY_MAX_WAIT_MS) {
          await sleep(wait);
          continue;
        }
        return { ok: false, status: 429, message: `觸發速率限制，需等待約 ${Math.ceil(wait / 1000)} 秒` };
      }
      return { ok: false, status: res.status, message: describeDiscordError(res) };
    }
    return { ok: false, status: 429, message: '重試後仍觸發速率限制' };
  }

  /* =========================================================================
   * 模組 6：Web Crypto AES-GCM 端對端加密
   * ========================================================================= */
  async function deriveAesKey(passphrase, salt) {
    const baseKey = await crypto.subtle.importKey(
      'raw',
      new TextEncoder().encode(passphrase),
      'PBKDF2',
      false,
      ['deriveKey']
    );
    return crypto.subtle.deriveKey(
      { name: 'PBKDF2', salt, iterations: PBKDF2_ITERATIONS, hash: 'SHA-256' },
      baseKey,
      { name: 'AES-GCM', length: 256 },
      false,
      ['encrypt', 'decrypt']
    );
  }

  async function buildSyncEnvelope(config, passphrase) {
    const updatedAt = Number(config.updatedAt) || 0;
    if (!passphrase) return { version: 1, encrypted: false, updatedAt, data: config };
    if (!globalThis.crypto || !crypto.subtle) throw new Error('此瀏覽器不支援 Web Crypto，無法加密');
    const salt = crypto.getRandomValues(new Uint8Array(16));
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const key = await deriveAesKey(passphrase, salt);
    const cipher = await crypto.subtle.encrypt(
      { name: 'AES-GCM', iv },
      key,
      new TextEncoder().encode(JSON.stringify(config))
    );
    return {
      version: 1,
      encrypted: true,
      updatedAt,
      salt: bytesToBase64(salt),
      iv: bytesToBase64(iv),
      cipherText: bytesToBase64(new Uint8Array(cipher)),
    };
  }

  async function openSyncEnvelope(envelope, passphrase) {
    if (!envelope || typeof envelope !== 'object' || envelope.version !== 1) {
      throw new Error('雲端設定格式無法辨識');
    }
    let config;
    if (envelope.encrypted === true) {
      if (!passphrase) throw new Error('雲端資料已加密，請先在同步設定填入加密密碼');
      if (!envelope.salt || !envelope.iv || !envelope.cipherText) throw new Error('加密資料欄位不完整');
      if (!globalThis.crypto || !crypto.subtle) throw new Error('此瀏覽器不支援 Web Crypto，無法解密');
      let plain;
      try {
        const key = await deriveAesKey(passphrase, base64ToBytes(envelope.salt));
        const buf = await crypto.subtle.decrypt(
          { name: 'AES-GCM', iv: base64ToBytes(envelope.iv) },
          key,
          base64ToBytes(envelope.cipherText)
        );
        plain = new TextDecoder().decode(buf);
      } catch (err) {
        throw new Error('解密失敗：加密密碼錯誤或雲端資料已毀損');
      }
      config = safeJsonParse(plain);
      if (!config) throw new Error('解密後資料不是有效的 JSON');
    } else {
      config = envelope.data;
    }
    if (!config || typeof config !== 'object') throw new Error('雲端設定內容為空');
    const normalized = normalizeConfig(config);
    normalized.updatedAt = Number(envelope.updatedAt) || normalized.updatedAt;
    return normalized;
  }

  /* ---------- 跨裝置同步連線碼 ---------- */
  function encodeConnectionCode(auth) {
    const payload = { githubToken: auth.githubToken, gistId: auth.gistId, passphrase: auth.passphrase || '' };
    return SYNC_CODE_PREFIX + utf8ToBase64(JSON.stringify(payload));
  }

  function decodeConnectionCode(code) {
    const s = str(code).trim();
    if (!s.startsWith(SYNC_CODE_PREFIX)) throw new Error('連線碼格式錯誤（應以 x2dc_sync_v1: 開頭）');
    let obj;
    try {
      obj = JSON.parse(base64ToUtf8(s.slice(SYNC_CODE_PREFIX.length)));
    } catch (e) {
      throw new Error('連線碼內容損毀，請重新複製完整連線碼');
    }
    const githubToken = str(obj && obj.githubToken).trim();
    const gistId = str(obj && obj.gistId).trim();
    if (!githubToken || !gistId) throw new Error('連線碼缺少 GitHub Token 或 Gist ID');
    if (!/^[0-9a-fA-F]{8,64}$/.test(gistId)) throw new Error('連線碼中的 Gist ID 格式錯誤');
    return { githubToken, gistId, passphrase: str(obj.passphrase) };
  }

  /* =========================================================================
   * 模組 7：GitHub Secret Gist 雙向同步
   * ========================================================================= */
  function describeGithubError(status, json) {
    const msg = json && json.message ? json.message : '';
    switch (status) {
      case 0:
        return '網路錯誤或請求被封鎖（請確認油猴已允許連線 api.github.com）';
      case 401:
        return 'GitHub Token 無效或已過期（401）';
      case 403:
        return `GitHub 拒絕存取（403）${msg ? '：' + msg : '，可能是 Token 權限不足或 API 速率限制'}`;
      case 404:
        return 'Gist 不存在，或 Token 無權存取此 Gist（404）';
      case 422:
        return `GitHub 驗證失敗（422）${msg ? '：' + msg : ''}`;
      default:
        return `GitHub API 錯誤（HTTP ${status}）${msg ? '：' + msg : ''}`;
    }
  }

  async function githubApi(method, path, token, body) {
    const url = GITHUB_API + path + (method === 'GET' ? (path.includes('?') ? '&' : '?') + 't=' + Date.now() : '');
    const headers = {
      Accept: 'application/vnd.github+json',
      Authorization: `Bearer ${token}`,
      'X-GitHub-Api-Version': '2022-11-28',
    };
    if (method === 'GET') headers['Cache-Control'] = 'no-cache';
    if (body !== undefined) headers['Content-Type'] = 'application/json';
    let res;
    try {
      res = await gmRequest({
        method,
        url,
        headers,
        data: body !== undefined ? JSON.stringify(body) : undefined,
        nocache: true,
        timeout: 20000,
      });
    } catch (err) {
      throw new Error(`無法連線 GitHub：${err.message}`);
    }
    const json = safeJsonParse(res.text);
    if (res.status >= 200 && res.status < 300) return json;
    throw new Error(describeGithubError(res.status, json));
  }

  // 所有同步操作序列化執行，避免推送與拉取互相覆蓋
  let syncQueue = Promise.resolve();
  function runSyncExclusive(task) {
    const run = syncQueue.then(task, task);
    syncQueue = run.catch(() => {});
    return run;
  }

  function setSyncStatus(level, message) {
    state.syncStatus = { level, message, at: Date.now() };
    refreshSyncPanel();
  }

  function requireAuth(auth) {
    if (!auth.githubToken) throw new Error('尚未設定 GitHub Token');
    if (!auth.gistId) throw new Error('尚未設定 Gist ID（請先建立或綁定同步 Gist）');
  }

  async function pushInternal(auth) {
    const cfg = loadConfig();
    const envelope = await buildSyncEnvelope(cfg, auth.passphrase);
    await githubApi('PATCH', `/gists/${encodeURIComponent(auth.gistId)}`, auth.githubToken, {
      files: { [GIST_FILE]: { content: JSON.stringify(envelope, null, 2) } },
    });
    saveAuth({ lastSyncedAt: Date.now() });
  }

  function syncPush({ silent = false } = {}) {
    return runSyncExclusive(async () => {
      const auth = loadAuth();
      try {
        requireAuth(auth);
        setSyncStatus('busy', '正在推送本機設定至雲端…');
        await pushInternal(auth);
        setSyncStatus('ok', '已推送本機設定至雲端');
        if (!silent) toast('⬆️ 已推送本機設定至雲端', { type: 'success' });
        return true;
      } catch (err) {
        setSyncStatus('error', `推送失敗：${err.message}`);
        throw err;
      }
    });
  }

  /**
   * 從 Gist 拉取設定。
   * force=false：僅當遠端 updatedAt 較新時覆寫本機；若本機較新（例如先前推送失敗）則補推送。
   * force=true：無條件以雲端覆寫本機。
   * 拉取寫入一律保留遠端時間戳且不觸發推送，避免多台電腦互相推送形成循環。
   */
  function syncPull({ force = false, silent = false } = {}) {
    return runSyncExclusive(async () => {
      const auth = loadAuth();
      try {
        requireAuth(auth);
        setSyncStatus('busy', '正在從雲端拉取設定…');
        const gist = await githubApi('GET', `/gists/${encodeURIComponent(auth.gistId)}`, auth.githubToken);
        const file = gist && gist.files ? gist.files[GIST_FILE] : null;
        if (!file) throw new Error(`Gist 中找不到 ${GIST_FILE}`);
        if (file.truncated) throw new Error('雲端設定檔過大（已被 GitHub 截斷），無法讀取');
        const envelope = safeJsonParse(file.content);
        if (!envelope || envelope.version !== 1) throw new Error('雲端設定格式無法辨識');
        const remoteAt = Number(envelope.updatedAt) || 0;
        const local = loadConfig();

        if (!force && remoteAt <= local.updatedAt) {
          if (remoteAt < local.updatedAt) {
            await pushInternal(auth);
            setSyncStatus('ok', '本機設定較新，已自動補推送至雲端');
            return 'pushed-local';
          }
          saveAuth({ lastSyncedAt: Date.now() });
          setSyncStatus('ok', '雲端與本機設定一致');
          if (!silent) toast('☁️ 雲端與本機設定一致，無需更新', { type: 'info' });
          return 'up-to-date';
        }

        const cfg = await openSyncEnvelope(envelope, auth.passphrase);
        writeConfigFromSync(cfg);
        saveAuth({ lastSyncedAt: Date.now() });
        setSyncStatus('ok', '已從雲端同步最新設定');
        toast('☁️ 已從雲端同步最新設定', { type: 'success' });
        return 'pulled';
      } catch (err) {
        setSyncStatus('error', `拉取失敗：${err.message}`);
        throw err;
      }
    });
  }

  function createSyncGist(token, passphrase) {
    return runSyncExclusive(async () => {
      try {
        if (!token) throw new Error('請先填入 GitHub Token');
        setSyncStatus('busy', '正在建立私密 Gist…');
        const cfg = loadConfig();
        if (!cfg.updatedAt) {
          cfg.updatedAt = Date.now();
          gmSet(KEY.CONFIG, cfg);
          applyConfig(cfg);
        }
        const envelope = await buildSyncEnvelope(cfg, passphrase);
        const gist = await githubApi('POST', '/gists', token, {
          description: 'X Share to Discord 設定同步（腳本自動產生，請勿手動編輯）',
          public: false,
          files: { [GIST_FILE]: { content: JSON.stringify(envelope, null, 2) } },
        });
        if (!gist || !gist.id) throw new Error('GitHub 未回傳 Gist ID');
        saveAuth({ enabled: true, githubToken: token, gistId: gist.id, passphrase, lastSyncedAt: Date.now() });
        setSyncStatus('ok', '已建立私密 Gist 並完成首次上傳');
        return gist.id;
      } catch (err) {
        setSyncStatus('error', `建立 Gist 失敗：${err.message}`);
        throw err;
      }
    });
  }

  function bindWithConnectionCode(code) {
    const creds = decodeConnectionCode(code); // 格式錯誤會直接拋出
    saveAuth({ enabled: true, githubToken: creds.githubToken, gistId: creds.gistId, passphrase: creds.passphrase });
    return syncPull({ force: true });
  }

  function autoPull() {
    const auth = loadAuth();
    if (!auth.enabled || !auth.githubToken || !auth.gistId) return;
    const last = Number(gmGet(KEY.PULL_AT, 0)) || 0;
    if (Date.now() - last < SYNC_PULL_INTERVAL) return;
    gmSet(KEY.PULL_AT, Date.now());
    syncPull({ silent: true }).catch((err) =>
      toast(`☁️ 雲端自動同步失敗：${err.message}`, { type: 'warn', duration: 7000 })
    );
  }

  /* =========================================================================
   * 模組 8：程式碼自動更新檢查
   * ========================================================================= */
  function sessionGet(key) {
    try {
      return window.sessionStorage.getItem(key);
    } catch (e) {
      return null;
    }
  }

  function sessionSet(key, value) {
    try {
      window.sessionStorage.setItem(key, value);
    } catch (e) {
      /* 無痕模式或儲存被封鎖時忽略 */
    }
  }

  const isNewerVersion = (v) => !!v && compareSemver(v, LOCAL_VERSION) > 0;

  function openInstallPage() {
    window.open(DOWNLOAD_URL, '_blank');
  }

  function showUpdateToast(version) {
    if (state.updateToast && state.updateToast.isOpen()) return;
    state.updateToast = toast(`🚀 X Share to Discord 有新版本 v${version}（目前 v${LOCAL_VERSION}）`, {
      type: 'info',
      duration: 0,
      actions: [{ label: '立即更新', primary: true, onClick: openInstallPage }],
      onClose: () => sessionSet(SESSION_DISMISS_KEY, version),
    });
  }

  function handleLatestVersion(version, manual) {
    state.latestVersion = version || '';
    renderPanelBanner();
    refreshMaintenancePanel();
    if (isNewerVersion(version)) {
      if (manual || sessionGet(SESSION_DISMISS_KEY) !== version) showUpdateToast(version);
    } else if (manual) {
      toast(`✅ 目前已是最新版本 v${LOCAL_VERSION}`, { type: 'success' });
    }
  }

  async function checkForUpdate({ manual = false } = {}) {
    const cached = gmGet(KEY.UPDATE, null) || {};
    if (!manual && cached.lastCheckedAt && Date.now() - cached.lastCheckedAt < UPDATE_CHECK_INTERVAL) {
      handleLatestVersion(cached.latestVersion, false);
      return;
    }
    const markChecked = () => gmSet(KEY.UPDATE, Object.assign({}, cached, { lastCheckedAt: Date.now() }));
    let res;
    try {
      res = await gmRequest({ url: `${UPDATE_URL}?t=${Date.now()}`, nocache: true, timeout: 15000 });
    } catch (err) {
      markChecked();
      if (manual) toast(`無法檢查更新：${err.message}`, { type: 'error' });
      return;
    }
    if (res.status !== 200) {
      // 儲存庫或檔案尚未發布時（如 404）安靜失敗，只在手動檢查時提示
      markChecked();
      if (manual) toast(`無法取得遠端版本（HTTP ${res.status}）`, { type: 'warn' });
      return;
    }
    const m = res.text.match(/^\s*\/\/\s*@version\s+(\S+)/m);
    if (!m) {
      markChecked();
      if (manual) toast('遠端檔案中找不到 @version 標記', { type: 'warn' });
      return;
    }
    gmSet(KEY.UPDATE, { lastCheckedAt: Date.now(), latestVersion: m[1] });
    handleLatestVersion(m[1], manual);
  }

  /* =========================================================================
   * 模組 9：樣式（頁面按鈕樣式 + Shadow DOM 面板樣式）
   * ========================================================================= */
  const BUTTON_CSS = `
.x2dc-btn-group{display:inline-flex;align-items:center;gap:2px;flex-shrink:0;margin-left:4px;}
.x2dc-btn{all:unset;box-sizing:border-box;position:relative;display:inline-flex;align-items:center;justify-content:center;gap:4px;min-width:34px;height:34px;padding:0 10px;border-radius:9999px;color:var(--x2dc-fg,rgb(113,118,123));font:500 13px/1 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,"Noto Sans TC","Microsoft JhengHei",sans-serif;cursor:pointer;user-select:none;white-space:nowrap;-webkit-tap-highlight-color:transparent;transition:background-color .2s ease,color .2s ease;}
.x2dc-btn.x2dc-icon-only{width:34px;padding:0;}
.x2dc-btn:hover,.x2dc-btn:focus-visible{background-color:var(--x2dc-accent-bg,rgba(88,101,242,.15));color:var(--x2dc-accent,#5865F2);}
.x2dc-btn:focus-visible{outline:2px solid var(--x2dc-accent,#5865F2);outline-offset:1px;}
.x2dc-btn.x2dc-sent{color:var(--x2dc-accent,#5865F2);}
.x2dc-btn.x2dc-unbound{opacity:.6;}
.x2dc-btn[disabled]{cursor:progress;}
.x2dc-icon{display:inline-flex;font-size:16px;line-height:1;}
.x2dc-label{font-size:13px;line-height:1;}
.x2dc-check{position:absolute;top:2px;right:2px;width:12px;height:12px;border-radius:50%;background:var(--x2dc-accent,#5865F2);color:#fff;font:700 8px/12px sans-serif;text-align:center;box-shadow:0 0 0 1.5px var(--x2dc-ring,#fff);pointer-events:none;}
.x2dc-btn.x2dc-loading .x2dc-icon,.x2dc-btn.x2dc-loading .x2dc-label,.x2dc-btn.x2dc-loading .x2dc-check{opacity:.2;}
.x2dc-spinner{position:absolute;top:50%;left:50%;width:16px;height:16px;margin:-8px 0 0 -8px;box-sizing:border-box;border:2px solid var(--x2dc-accent,#5865F2);border-right-color:transparent;border-radius:50%;animation:x2dc-spin .7s linear infinite;}
@keyframes x2dc-spin{to{transform:rotate(360deg)}}
`;

  const UI_CSS = `
:host{all:initial;}
*,*::before,*::after{box-sizing:border-box;}
.ui{--bg:#313338;--bg-2:#2b2d31;--bg-3:#1e1f22;--bg-hover:#393c41;--line:#3f4147;--text:#dbdee1;--strong:#f2f3f5;--muted:#949ba4;--accent:#5865f2;--accent-hover:#4752c4;--danger:#da373c;--success:#23a55a;--warn:#f0b232;--radius:8px;
  font:14px/1.5 "gg sans","Noto Sans TC","Microsoft JhengHei","PingFang TC",system-ui,-apple-system,sans-serif;color:var(--text);}
${BUTTON_CSS}
/* ---------- Toast ---------- */
.toasts{position:fixed;right:16px;bottom:16px;display:flex;flex-direction:column;align-items:flex-end;gap:8px;max-width:min(400px,calc(100vw - 32px));pointer-events:none;z-index:2;}
.toast{pointer-events:auto;display:flex;align-items:flex-start;gap:10px;padding:10px 12px;border-radius:var(--radius);background:var(--bg-3);color:var(--strong);border-left:4px solid var(--accent);box-shadow:0 8px 24px rgba(0,0,0,.45);animation:toast-in .2s ease;}
.toast.success{border-left-color:var(--success);} .toast.error{border-left-color:var(--danger);} .toast.warn{border-left-color:var(--warn);}
.toast.leaving{opacity:0;transform:translateY(6px);transition:all .2s ease;}
.toast-msg{flex:1;white-space:pre-line;word-break:break-word;font-size:13px;}
.toast-actions{display:flex;gap:6px;margin-top:8px;}
.toast-close{all:unset;cursor:pointer;color:var(--muted);font-size:14px;line-height:1;padding:2px 4px;border-radius:4px;}
.toast-close:hover{color:var(--strong);background:var(--bg-hover);}
@keyframes toast-in{from{opacity:0;transform:translateY(8px);}to{opacity:1;transform:none;}}
/* ---------- Modal ---------- */
.overlay{position:fixed;inset:0;background:rgba(0,0,0,.62);display:flex;align-items:center;justify-content:center;padding:16px;z-index:1;}
.dialog{width:min(920px,100%);max-height:calc(100vh - 32px);display:flex;flex-direction:column;background:var(--bg);border-radius:12px;box-shadow:0 16px 48px rgba(0,0,0,.6);overflow:hidden;color-scheme:dark;outline:none;}
.head,.tabs,.foot,.banner{flex-shrink:0;}
.head{display:flex;align-items:center;gap:10px;padding:14px 18px;background:var(--bg-2);border-bottom:1px solid var(--line);}
.head h2{margin:0;font-size:16px;color:var(--strong);flex:1;}
.ver{font-size:12px;color:var(--muted);}
.icon-btn{all:unset;cursor:pointer;width:30px;height:30px;display:inline-flex;align-items:center;justify-content:center;border-radius:6px;color:var(--muted);font-size:16px;}
.icon-btn:hover{background:var(--bg-hover);color:var(--strong);}
.banner{display:block;width:100%;border:0;cursor:pointer;padding:10px 18px;background:linear-gradient(90deg,#5865f2,#eb459e);color:#fff;font:600 14px/1.4 inherit;text-align:left;}
.banner:hover{filter:brightness(1.08);}
.tabs{display:flex;gap:4px;padding:8px 12px 0;background:var(--bg-2);border-bottom:1px solid var(--line);overflow-x:auto;}
.tab{all:unset;cursor:pointer;padding:8px 12px;border-radius:6px 6px 0 0;color:var(--muted);font-weight:600;font-size:13px;white-space:nowrap;border-bottom:2px solid transparent;}
.tab:hover{color:var(--text);background:var(--bg-hover);}
.tab.active{color:var(--strong);border-bottom-color:var(--accent);}
.body{flex:1;overflow:auto;padding:16px 18px;overscroll-behavior:contain;}
.foot{display:flex;align-items:center;gap:8px;padding:12px 18px;background:var(--bg-2);border-top:1px solid var(--line);}
.dirty{flex:1;font-size:12px;color:var(--muted);} .dirty.on{color:var(--warn);}
/* ---------- 共用元件 ---------- */
.btn{all:unset;box-sizing:border-box;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:6px;padding:7px 14px;border-radius:6px;background:#4e5058;color:#fff;font-size:13px;font-weight:600;line-height:1.3;white-space:nowrap;transition:background .15s;}
.btn:hover{background:#6d6f78;} .btn:focus-visible{outline:2px solid var(--accent);outline-offset:2px;}
.btn.primary{background:var(--accent);} .btn.primary:hover{background:var(--accent-hover);}
.btn.danger{background:var(--danger);} .btn.danger:hover{background:#a12828;}
.btn.success{background:var(--success);} .btn.success:hover{background:#1a7f43;}
.btn.ghost{background:transparent;color:var(--text);border:1px solid var(--line);} .btn.ghost:hover{background:var(--bg-hover);}
.btn.sm{padding:4px 10px;font-size:12px;}
.btn[disabled]{opacity:.5;cursor:not-allowed;pointer-events:none;}
.row{display:flex;flex-wrap:wrap;align-items:center;gap:8px;}
.stack{display:flex;flex-direction:column;gap:12px;}
.card{background:var(--bg-2);border:1px solid var(--line);border-radius:var(--radius);padding:14px;}
.card.off{opacity:.6;}
.card-head{display:flex;flex-wrap:wrap;align-items:center;gap:10px;margin-bottom:12px;}
.card-title{flex:1;font-weight:700;color:var(--strong);min-width:80px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;}
.section-title{margin:0 0 10px;font-size:14px;color:var(--strong);}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(220px,1fr));gap:12px;}
.field{display:flex;flex-direction:column;gap:4px;min-width:0;}
.field.full{grid-column:1/-1;}
.field > span{font-size:12px;font-weight:700;color:var(--muted);}
.input{width:100%;padding:8px 10px;border-radius:6px;border:1px solid var(--bg-3);background:var(--bg-3);color:var(--strong);font:13px/1.4 inherit;outline:none;}
.input:focus{border-color:var(--accent);}
.input.invalid{border-color:var(--danger);}
textarea.input{resize:vertical;min-height:70px;font-family:Consolas,"Cascadia Code",monospace;}
.with-btn{display:flex;gap:6px;} .with-btn .input{flex:1;min-width:0;}
.err{font-size:12px;color:#fa777c;}
.err:empty{display:none;}
.hint{font-size:12px;color:var(--muted);margin:0;}
.hint a,.link{color:#00a8fc;text-decoration:none;} .hint a:hover,.link:hover{text-decoration:underline;}
.empty{padding:24px;text-align:center;color:var(--muted);border:1px dashed var(--line);border-radius:var(--radius);}
.chips{display:flex;flex-wrap:wrap;gap:6px;}
.chip{all:unset;cursor:pointer;padding:3px 8px;border-radius:999px;background:var(--bg-3);color:#c9cdfb;font:12px/1.4 Consolas,monospace;border:1px solid var(--line);}
.chip:hover{border-color:var(--accent);color:#fff;}
.checks{display:flex;flex-wrap:wrap;gap:8px;}
.check{display:inline-flex;align-items:center;gap:6px;padding:5px 10px;border-radius:6px;background:var(--bg-3);cursor:pointer;font-size:13px;}
.check input{accent-color:var(--accent);margin:0;}
.switch{position:relative;display:inline-flex;align-items:center;gap:8px;cursor:pointer;font-size:13px;}
.switch input{position:absolute;opacity:0;width:0;height:0;}
.switch .track{width:36px;height:20px;border-radius:999px;background:#80848e;position:relative;transition:background .15s;flex-shrink:0;}
.switch .track::after{content:"";position:absolute;top:2px;left:2px;width:16px;height:16px;border-radius:50%;background:#fff;transition:transform .15s;}
.switch input:checked + .track{background:var(--success);}
.switch input:checked + .track::after{transform:translateX(16px);}
.switch input:focus-visible + .track{outline:2px solid var(--accent);outline-offset:2px;}
.preview{display:inline-flex;align-items:center;gap:8px;padding:4px 10px;border-radius:999px;background:#000;--x2dc-fg:#71767b;--x2dc-ring:#000;}
.sample{margin:0;padding:8px 10px;border-radius:6px;background:var(--bg-3);color:var(--text);font:12px/1.5 Consolas,monospace;white-space:pre-wrap;word-break:break-all;max-height:120px;overflow:auto;}
.color-row{display:flex;gap:6px;align-items:center;}
.color-row input[type=color]{width:40px;height:34px;padding:0;border:0;border-radius:6px;background:none;cursor:pointer;flex-shrink:0;}
.status{display:flex;align-items:center;gap:8px;padding:10px 12px;border-radius:6px;background:var(--bg-3);font-size:13px;}
.dot{width:10px;height:10px;border-radius:50%;background:#80848e;flex-shrink:0;}
.dot.ok{background:var(--success);} .dot.error{background:var(--danger);} .dot.busy{background:var(--warn);animation:pulse 1s infinite;}
@keyframes pulse{50%{opacity:.35;}}
.kv{display:grid;grid-template-columns:max-content 1fr;gap:6px 16px;margin:0;font-size:13px;}
.kv dt{color:var(--muted);} .kv dd{margin:0;color:var(--strong);word-break:break-all;}
.warnbox{padding:10px 12px;border-radius:6px;background:rgba(240,178,50,.1);border:1px solid rgba(240,178,50,.35);color:#f8d47a;font-size:12px;}
@media (max-width:640px){.head,.body,.foot{padding-left:12px;padding-right:12px;}.foot{flex-wrap:wrap;justify-content:flex-end;}.dirty{flex-basis:100%;}}
`;

  function ensurePageStyle() {
    if (document.getElementById('x2dc-page-style')) return;
    const style = document.createElement('style');
    style.id = 'x2dc-page-style';
    style.textContent = BUTTON_CSS;
    (document.head || document.documentElement).appendChild(style);
  }

  /* =========================================================================
   * 模組 10：DOM 工具（安全建構元素、剪貼簿、下載）
   * ========================================================================= */
  const PROP_KEYS = new Set(['value', 'checked', 'disabled', 'selected', 'htmlFor', 'tabIndex', 'type', 'maxLength']);

  /** h(tag, props, ...children)：文字一律走 textContent / TextNode，杜絕 HTML 注入 */
  function h(tag, props, ...children) {
    const node = document.createElement(tag);
    if (props) {
      for (const [k, v] of Object.entries(props)) {
        if (v == null || v === false) continue;
        if (k === 'class') node.className = v;
        else if (k === 'text') node.textContent = str(v);
        else if (k === 'style' && typeof v === 'object') {
          for (const [sk, sv] of Object.entries(v)) node.style.setProperty(sk, sv);
        } else if (k === 'dataset') Object.assign(node.dataset, v);
        else if (k.startsWith('on') && typeof v === 'function') node.addEventListener(k.slice(2), v);
        else if (PROP_KEYS.has(k)) node[k] = v;
        else node.setAttribute(k, v === true ? '' : str(v));
      }
    }
    appendChildren(node, children);
    return node;
  }

  function appendChildren(node, children) {
    for (const c of children) {
      if (c == null || c === false) continue;
      if (Array.isArray(c)) appendChildren(node, c);
      else node.appendChild(c instanceof Node ? c : document.createTextNode(str(c)));
    }
  }

  async function copyText(text) {
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(text);
        return true;
      }
    } catch (e) {
      /* 改用備援方式 */
    }
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.setAttribute('readonly', '');
    ta.style.cssText = 'position:fixed;top:-1000px;left:-1000px;opacity:0;';
    document.body.appendChild(ta);
    ta.select();
    let ok = false;
    try {
      ok = document.execCommand('copy');
    } catch (e) {
      ok = false;
    }
    ta.remove();
    return ok;
  }

  function downloadText(filename, text) {
    const blob = new Blob([text], { type: 'application/json;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = h('a', { href: url, download: filename, style: { display: 'none' } });
    ensureUiRoot().shadow.appendChild(a); // 放在 Shadow DOM 內，避免 X 的點擊委派攔截
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 5000);
  }

  /* =========================================================================
   * 模組 11：UI 根節點（Shadow DOM）與 Toast
   * ========================================================================= */
  let uiRoot = null;

  function ensureUiRoot() {
    if (uiRoot) {
      if (!uiRoot.host.isConnected) (document.body || document.documentElement).appendChild(uiRoot.host);
      return uiRoot;
    }
    const host = document.createElement('div');
    host.id = 'x2dc-ui-host';
    host.style.cssText = 'position:fixed;top:0;left:0;width:0;height:0;z-index:2147483647;';
    // 阻止鍵盤事件冒泡到 X，避免在設定面板輸入時觸發 X 的快捷鍵（如 j / k / l）
    ['keydown', 'keyup', 'keypress'].forEach((type) => host.addEventListener(type, (e) => e.stopPropagation()));
    const shadow = host.attachShadow({ mode: 'open' });
    const style = document.createElement('style');
    style.textContent = UI_CSS;
    const wrap = h('div', { class: 'ui' });
    const modalLayer = h('div', { class: 'modal-layer' });
    const toasts = h('div', { class: 'toasts', 'aria-live': 'polite' });
    wrap.append(modalLayer, toasts);
    shadow.append(style, wrap);
    (document.body || document.documentElement).appendChild(host);
    uiRoot = { host, shadow, wrap, modalLayer, toasts };
    return uiRoot;
  }

  /**
   * 顯示 Toast。type: success | error | warn | info；duration=0 代表常駐直到使用者關閉。
   * onClose(reason)：reason 為 dismiss | action | timeout。回傳 { close, isOpen }。
   */
  function toast(message, { type = 'info', duration = 4500, actions = [], onClose } = {}) {
    if (typeof document === 'undefined') {
      console.log('[X2DC]', message);
      return { close() {}, isOpen: () => false };
    }
    const root = ensureUiRoot();
    let open = true;
    const box = h('div', { class: `toast ${type}`, role: type === 'error' ? 'alert' : 'status' });
    const close = (reason) => {
      if (!open) return;
      open = false;
      box.classList.add('leaving');
      setTimeout(() => box.remove(), 220);
      if (typeof onClose === 'function') onClose(reason || 'dismiss');
    };
    const content = h('div', { class: 'toast-msg' }, message);
    if (actions.length) {
      content.appendChild(
        h(
          'div',
          { class: 'toast-actions' },
          actions.map((a) =>
            h('button', {
              class: `btn sm ${a.primary ? 'primary' : 'ghost'}`,
              type: 'button',
              text: a.label,
              onclick: () => {
                try {
                  if (a.onClick) a.onClick();
                } finally {
                  close('action');
                }
              },
            })
          )
        )
      );
    }
    box.append(
      content,
      h('button', {
        class: 'toast-close',
        type: 'button',
        title: '關閉',
        'aria-label': '關閉',
        text: '✕',
        onclick: () => close('dismiss'),
      })
    );
    root.toasts.appendChild(box);
    while (root.toasts.children.length > 5) root.toasts.firstElementChild.remove();
    if (duration > 0) setTimeout(() => close('timeout'), duration);
    return { close, isOpen: () => open };
  }

  /* =========================================================================
   * 模組 12：X 推文 DOM 解析（排除引用推文）
   * ========================================================================= */
  /*
   * X 的 DOM 有兩代，兩者都要支援：
   * - 舊版：article[data-testid="tweet"]、[data-testid="reply"] 等 testid、<time datetime>。
   * - 新版（2026-12 起陸續推出）：完全移除 data-testid；外層為 <article role="none">，
   *   引用推文是 div[role="link"] 內「巢狀」的 <article>；發文時間只剩 /status/ 連結文字，沒有 <time>。
   * 一律以「不在其他 article 內的最外層 article」作為貼文單位。
   */
  const TWEET_SELECTOR = 'article';
  const STATUS_RE = /\/([^/?#]+)\/status\/(\d+)/;
  const TWITTER_EPOCH = 1288834974657n;

  /** 取得頁面上所有最外層貼文 article（排除巢狀在其他 article 內的引用推文） */
  function getTweetArticles(root) {
    return Array.from((root || document).querySelectorAll(TWEET_SELECTOR)).filter(
      (a) => !(a.parentElement && a.parentElement.closest(TWEET_SELECTOR))
    );
  }

  /** 由任一節點找出所屬的最外層貼文 article */
  function findTweetArticle(el) {
    let a = el.closest(TWEET_SELECTOR);
    while (a && a.parentElement) {
      const outer = a.parentElement.closest(TWEET_SELECTOR);
      if (!outer) break;
      a = outer;
    }
    return a;
  }

  /**
   * 找出主貼文底部互動列。
   * 舊版：從 [data-testid="reply"] 找所在的 div[role="group"]（或同時含 like 與 retweet 的祖先）。
   * 新版：取屬於本 article（非巢狀引用 article、非引用框）且含 3 個以上按鈕／連結的 [role="group"]。
   */
  function findActionBar(article) {
    for (const reply of article.querySelectorAll('[data-testid="reply"]')) {
      const group = reply.closest('div[role="group"]');
      if (group && group !== article && article.contains(group)) return group;
      let p = reply.parentElement;
      while (p && p !== article) {
        if (
          p.querySelector('[data-testid="like"],[data-testid="unlike"]') &&
          p.querySelector('[data-testid="retweet"],[data-testid="unretweet"]')
        ) {
          return p;
        }
        p = p.parentElement;
      }
    }
    const candidates = Array.from(article.querySelectorAll('[role="group"]')).filter(
      (g) =>
        g.closest(TWEET_SELECTOR) === article &&
        !g.classList.contains('x2dc-btn-group') &&
        g.querySelectorAll('button, [role="button"], a[href]').length >= 3
    );
    // 優先選擇不在 div[role="link"] 內者；最後一個通常是貼文底部互動列
    const outside = candidates.filter((g) => !g.closest('div[role="link"]'));
    const list = outside.length ? outside : candidates;
    return list.length ? list[list.length - 1] : null;
  }

  /**
   * 判斷節點是否位於引用推文（Quote Tweet）框內。
   * - 新版：引用推文是巢狀的 <article>，節點最近的 article 不是本 article 即屬引用。
   * - 舊版：引用卡片包在 article 內部的 div[role="link"]（X 的 <a> 也帶 role="link"，因此只比對 div）。
   *   若某個 div[role="link"] 同時包住主互動列，代表它是主貼文外框而非引用框，不可排除。
   */
  function isInQuote(node, article, bar) {
    const ownArticle = node.closest(TWEET_SELECTOR);
    if (ownArticle && ownArticle !== article && article.contains(ownArticle)) return true;
    const link = node.closest('div[role="link"]');
    if (!link || link === article || !article.contains(link)) return false;
    const actionBar = bar === undefined ? findActionBar(article) : bar;
    return !(actionBar && link.contains(actionBar));
  }

  /** 由推文 ID（Snowflake）推算發文時間，供新版 DOM 無 <time> 時使用 */
  function snowflakeToIso(id) {
    try {
      const offset = BigInt(id) >> 22n;
      // 2010-11 以前的舊式流水號 ID 不含時間資訊（offset 為 0）；不以 Date.now() 作上限，避免本機時鐘落後時失效
      if (offset > 0n) return new Date(Number(offset + TWITTER_EPOCH)).toISOString();
    } catch (e) {
      /* ID 格式異常 */
    }
    return '';
  }

  function mainNodes(article, selector) {
    const bar = findActionBar(article);
    return Array.from(article.querySelectorAll(selector)).filter((n) => !isInQuote(n, article, bar));
  }

  function extractStatusInfo(article) {
    // 1) 主貼文 <time> 外層的 /status/ 連結
    for (const t of mainNodes(article, 'time')) {
      const a = t.closest('a[href*="/status/"]');
      const m = a && (a.getAttribute('href') || '').match(STATUS_RE);
      if (m) return { user: m[1], id: m[2] };
    }
    // 2) 互動列中的「查看貼文分析」連結（/user/status/id/analytics），必屬主貼文
    const bar = findActionBar(article);
    if (bar) {
      for (const a of bar.querySelectorAll('a[href*="/status/"]')) {
        const m = (a.getAttribute('href') || '').match(STATUS_RE);
        if (m) return { user: m[1], id: m[2] };
      }
    }
    // 3) 主貼文中其他 /status/ 連結（時間連結、相片連結等，同屬主貼文 ID）
    for (const a of mainNodes(article, 'a[href*="/status/"]')) {
      const m = (a.getAttribute('href') || '').match(STATUS_RE);
      if (m) return { user: m[1], id: m[2] };
    }
    // 4) 詳情頁焦點貼文無任何連結：從網址列解析
    const m = window.location.pathname.match(/^\/([^/]+)\/status\/(\d+)/);
    if (m) return { user: m[1], id: m[2] };
    return null;
  }

  /** 取得節點文字，並把 X 以 <img alt> 呈現的 Emoji 還原為文字 */
  function textWithEmoji(node) {
    let out = '';
    node.childNodes.forEach((child) => {
      if (child.nodeType === 3) out += child.nodeValue;
      else if (child.nodeType === 1) {
        if (child.tagName === 'IMG') out += child.getAttribute('alt') || '';
        else if (child.tagName === 'BR') out += '\n';
        else out += textWithEmoji(child);
      }
    });
    return out;
  }

  function upgradeImageUrl(src) {
    try {
      const u = new URL(src, window.location.href);
      if (u.hostname === 'pbs.twimg.com' && u.pathname.startsWith('/media/')) u.searchParams.set('name', 'large');
      return u.toString();
    } catch (e) {
      return src;
    }
  }

  function extractTweetData(article) {
    const status = extractStatusInfo(article);
    if (!status) return null;

    const bar = findActionBar(article);
    const main = (selector) => Array.from(article.querySelectorAll(selector)).filter((n) => !isInQuote(n, article, bar));
    const userPath = `/${status.user}`.toLowerCase();
    const isAuthorLink = (a) => (a.getAttribute('href') || '').toLowerCase() === userPath;

    // 推主名稱與帳號
    let authorName = '';
    let authorHandle = '';
    const userBlock = main('[data-testid="User-Name"]')[0];
    if (userBlock) {
      // 舊版 DOM
      const lines = (userBlock.innerText || textWithEmoji(userBlock))
        .split('\n')
        .map((s) => s.trim())
        .filter(Boolean);
      authorHandle = lines.find((s) => /^@\w+$/.test(s)) || '';
      const nameLink = userBlock.querySelector('a[href^="/"]');
      authorName = (nameLink ? textWithEmoji(nameLink).trim() : '') || lines.find((s) => !s.startsWith('@')) || '';
    } else {
      // 新版 DOM：連到推主個人頁、文字不以 @ 開頭的連結即為顯示名稱
      for (const a of main('a[href]')) {
        // 略過頭像連結（名稱中的 Emoji 也是 <img>，因此只排除大頭貼圖片）
        if (!isAuthorLink(a) || a.querySelector('img[src*="/profile_images/"]')) continue;
        const t = textWithEmoji(a).replace(/\s+/g, ' ').trim();
        if (!t) continue;
        if (t.startsWith('@')) {
          if (!authorHandle && /^@\w+$/.test(t)) authorHandle = t;
        } else if (!authorName) {
          authorName = t;
        }
      }
    }
    if (authorName.startsWith('@')) authorName = '';
    if (!authorHandle) authorHandle = '@' + status.user;

    // 內文：舊版 tweetText；新版為帶 lang 屬性的內文區塊
    const textEl = main('[data-testid="tweetText"]')[0] || main('div[lang]')[0];
    const text = textEl ? textWithEmoji(textEl).trim() : '';

    // 首張圖片：舊版 tweetPhoto；新版直接找 pbs.twimg.com/media 圖片；最後退回影片封面
    const photo = main('[data-testid="tweetPhoto"] img')[0] || main('img[src*="pbs.twimg.com/media/"]')[0];
    const poster = main('video[poster]')[0];
    const imageSrc = photo ? photo.getAttribute('src') : poster ? poster.getAttribute('poster') : '';

    const avatar =
      main('[data-testid="Tweet-User-Avatar"] img')[0] ||
      main('img[src*="/profile_images/"]').find((img) => {
        const a = img.closest('a[href]');
        return !a || isAuthorLink(a);
      });

    const timeEl = main('time[datetime]')[0];
    const isoTime = (timeEl && timeEl.getAttribute('datetime')) || snowflakeToIso(status.id);

    return {
      id: status.id,
      user: status.user,
      authorName,
      authorHandle,
      text,
      imageUrl: imageSrc ? upgradeImageUrl(imageSrc) : '',
      avatarUrl: avatar ? avatar.getAttribute('src') || '' : '',
      isoTime,
    };
  }

  /* =========================================================================
   * 模組 13：按鈕注入（MutationObserver + requestAnimationFrame 批次掃描）
   * ========================================================================= */
  const ISOLATE_EVENTS = [
    'click', 'dblclick', 'auxclick', 'mousedown', 'mouseup',
    'pointerdown', 'pointerup', 'touchstart', 'touchend', 'keydown', 'keyup',
  ];

  /** 攔截事件冒泡，確保點擊分享按鈕絕不觸發 X 貼文卡片整塊點擊跳轉 */
  function isolateEvents(el) {
    ISOLATE_EVENTS.forEach((type) =>
      el.addEventListener(
        type,
        (e) => {
          e.stopPropagation();
          if (type === 'click' || type === 'dblclick' || type === 'auxclick') e.preventDefault();
        },
        type.startsWith('touch') ? { passive: true } : false
      )
    );
  }

  function resolveDestinations(button, config) {
    const cfg = config || state.config;
    return button.destinationIds
      .map((id) => cfg.destinations.find((d) => d.id === id))
      .filter((d) => d && isValidWebhookUrl(d.webhookUrl) && isValidThreadId(d.threadId));
  }

  function buttonTitle(button, dests, sent) {
    const name = button.label || button.icon || '分享';
    const target = dests.length ? dests.map((d) => d.name).join(', ') : '（尚未設定有效目標，點擊開啟設定）';
    return `${name} → ${target}${sent ? '\n✓ 已發送過（可再次發送）' : ''}`;
  }

  /** 產生按鈕外觀（頁面與設定面板預覽共用），不含事件 */
  function buildButtonElement(button, { sent = false, loading = false, unbound = false, title = '' } = {}) {
    const accent = normalizeHex(button.accentColor);
    const classes = ['x2dc-btn'];
    if (button.iconOnly) classes.push('x2dc-icon-only');
    if (sent) classes.push('x2dc-sent');
    if (loading) classes.push('x2dc-loading');
    if (unbound) classes.push('x2dc-unbound');
    const btn = h('button', {
      type: 'button',
      class: classes.join(' '),
      title: title || null,
      'aria-label': title || button.label || button.icon || '分享到 Discord',
      disabled: loading,
      style: { '--x2dc-accent': accent, '--x2dc-accent-bg': hexToRgba(accent, 0.15) },
    });
    const icon = button.icon || (button.iconOnly || !button.label ? '🔗' : '');
    if (icon) btn.appendChild(h('span', { class: 'x2dc-icon', text: icon }));
    if (!button.iconOnly && button.label) btn.appendChild(h('span', { class: 'x2dc-label', text: button.label }));
    if (sent) btn.appendChild(h('span', { class: 'x2dc-check', 'aria-hidden': 'true', text: '✓' }));
    if (loading) btn.appendChild(h('span', { class: 'x2dc-spinner', 'aria-hidden': 'true' }));
    return btn;
  }

  /** 讀取 X 原生互動按鈕的次要文字色與頁面底色，自動相容淺色／Dim／Lights out 主題 */
  function detectColors(bar) {
    let fg = '';
    let ring = '';
    try {
      const ref =
        bar.querySelector('[data-testid="reply"]') ||
        Array.from(bar.querySelectorAll('button, [role="button"]')).find((b) => !b.closest('.x2dc-btn-group'));
      if (ref) fg = window.getComputedStyle(ref.querySelector('div[dir]') || ref).color;
      ring = window.getComputedStyle(document.body).backgroundColor;
    } catch (e) {
      /* 取色失敗時使用預設色 */
    }
    if (!ring || ring === 'rgba(0, 0, 0, 0)' || ring === 'transparent') ring = '#ffffff';
    return { fg: fg || 'rgb(113, 118, 123)', ring };
  }

  function renderGroup(group, bar, buttons, tweetId) {
    group.textContent = '';
    group.dataset.rev = String(state.renderRev);
    group.dataset.tweetId = tweetId;
    const colors = detectColors(bar);
    group.style.setProperty('--x2dc-fg', colors.fg);
    group.style.setProperty('--x2dc-ring', colors.ring);
    buttons.forEach((b) => {
      const key = `${tweetId}:${b.id}`;
      const dests = resolveDestinations(b);
      const sent = !!tweetId && state.history.has(key);
      const btn = buildButtonElement(b, {
        sent,
        loading: state.inflight.has(key),
        unbound: dests.length === 0,
        title: buttonTitle(b, dests, sent),
      });
      btn.dataset.x2dcButtonId = b.id;
      isolateEvents(btn);
      btn.addEventListener('click', () => onShareClick(b.id, btn));
      group.appendChild(btn);
    });
  }

  function createGroup() {
    const group = h('div', { class: 'x2dc-btn-group' });
    isolateEvents(group);
    return group;
  }

  function enabledButtons() {
    return state.config.buttons.filter((b) => b.enabled).sort((a, b) => a.order - b.order);
  }

  function processArticle(article, buttons) {
    const bar = findActionBar(article);
    if (!bar) return;
    // 以實際節點存在與否判斷（React 重繪可能洗掉節點），而非只看 attribute
    let group = article.querySelector('.x2dc-btn-group');
    if (group && group.parentElement !== bar) {
      group.remove();
      group = null;
    }
    if (!buttons.length) {
      if (group) group.remove();
      return;
    }
    const status = extractStatusInfo(article);
    const tweetId = status ? status.id : '';
    if (!group) {
      group = createGroup();
      bar.appendChild(group);
    } else if (bar.lastElementChild !== group) {
      bar.appendChild(group); // React 補上新節點時，保持自訂按鈕在同一排最右側
    }
    if (group.dataset.rev !== String(state.renderRev) || group.dataset.tweetId !== tweetId) {
      renderGroup(group, bar, buttons, tweetId);
    }
  }

  function scanAll() {
    if (!state.config) return;
    state.scanCount++;
    const buttons = enabledButtons();
    getTweetArticles().forEach((article) => {
      try {
        processArticle(article, buttons);
      } catch (err) {
        state.lastError = `${err && err.name}: ${err && err.message}`;
        console.warn('[X2DC] 注入按鈕失敗', err);
      }
    });
  }

  /** 診斷目前頁面的注入狀態（油猴選單「🩺 診斷按鈕注入」） */
  function diagnoseInjection() {
    const articles = getTweetArticles();
    const bars = articles.filter((a) => findActionBar(a)).length;
    const groups = document.querySelectorAll('.x2dc-btn-group').length;
    const firstGroup = document.querySelector('.x2dc-btn-group');
    let rect = '無';
    if (firstGroup) {
      const r = firstGroup.getBoundingClientRect();
      rect = `${Math.round(r.width)}×${Math.round(r.height)} @ (${Math.round(r.x)}, ${Math.round(r.y)})`;
    }
    const lines = [
      `🩺 X Share to Discord v${LOCAL_VERSION} 診斷`,
      `貼文 article：${articles.length}`,
      `找到互動列：${bars}`,
      `已注入按鈕群組：${groups}（第一組尺寸 ${rect}）`,
      `啟用中的按鈕：${enabledButtons().length} / ${state.config.buttons.length}`,
      `掃描次數：${state.scanCount}`,
      `最後錯誤：${state.lastError || '無'}`,
    ];
    console.info('[X2DC]', lines.join(' | '));
    toast(lines.join('\n'), { type: 'info', duration: 0 });
  }

  /**
   * 下一幀執行：requestAnimationFrame 與 setTimeout 競速，先到者執行一次。
   * 瀏覽器在部分情況（分頁休眠、視窗被遮蔽、效率模式、油猴沙盒限制）不會觸發 rAF，
   * 若只依賴 rAF 會導致掃描永遠不執行、按鈕完全不出現。
   */
  function nextFrame(cb) {
    let done = false;
    const run = () => {
      if (done) return;
      done = true;
      cb();
    };
    try {
      if (typeof window.requestAnimationFrame === 'function') window.requestAnimationFrame(run);
    } catch (e) {
      /* 由 setTimeout 備援 */
    }
    setTimeout(run, 120);
  }

  let scanQueued = false;
  function scheduleScan() {
    if (scanQueued || typeof document === 'undefined') return;
    scanQueued = true;
    nextFrame(() => {
      scanQueued = false;
      scanAll();
    });
  }

  function rerenderAll() {
    state.renderRev++;
    scheduleScan();
  }

  function isOwnNode(n) {
    return (
      n.nodeType === 1 &&
      (n.id === 'x2dc-ui-host' || n.id === 'x2dc-page-style' || (n.classList && n.classList.contains('x2dc-btn-group')))
    );
  }

  function isOwnMutation(m) {
    const t = m.target;
    if (t.nodeType === 1 && t.closest && t.closest('.x2dc-btn-group')) return true;
    // 只把「新增自己的節點」視為自身變動；自身節點被移除（React 重繪洗掉）必須重新掃描補掛
    if (m.removedNodes.length) return false;
    return m.addedNodes.length > 0 && [...m.addedNodes].every(isOwnNode);
  }

  function startObserver() {
    const observer = new MutationObserver((mutations) => {
      for (const m of mutations) {
        if (!isOwnMutation(m)) {
          scheduleScan();
          return;
        }
      }
    });
    observer.observe(document.body, { childList: true, subtree: true });
    scheduleScan();
  }

  /* =========================================================================
   * 模組 14：分享流程（多頻道併發發送）
   * ========================================================================= */
  async function onShareClick(buttonId, btnEl) {
    const button = state.config.buttons.find((b) => b.id === buttonId);
    if (!button) return;
    const article = findTweetArticle(btnEl);
    if (!article) {
      toast('找不到對應的貼文，請重新整理頁面後再試', { type: 'error' });
      return;
    }
    const dests = resolveDestinations(button);
    if (!dests.length) {
      toast('此按鈕尚未綁定有效的 Discord 目標，請先完成設定', { type: 'warn' });
      openSettings(state.config.destinations.length ? 'buttons' : 'destinations');
      return;
    }
    const tweet = extractTweetData(article);
    if (!tweet) {
      toast('無法解析此貼文的網址與 ID', { type: 'error' });
      return;
    }
    const key = `${tweet.id}:${button.id}`;
    if (state.inflight.has(key)) return;

    state.inflight.add(key);
    rerenderAll();
    try {
      const payload = buildPayload(button, tweet);
      const settled = await Promise.allSettled(dests.map((d) => postWebhook(d, payload)));
      const results = settled.map((s, i) =>
        Object.assign(
          { dest: dests[i] },
          s.status === 'fulfilled'
            ? s.value
            : { ok: false, status: 0, message: str(s.reason && s.reason.message) || '未知錯誤' }
        )
      );
      const ok = results.filter((r) => r.ok);
      const failed = results.filter((r) => !r.ok);
      const skipped = button.destinationIds.length - dests.length;
      if (ok.length) addHistory([key]);

      const failLines = failed.map((r) => `・${r.dest.name}：${r.status ? `HTTP ${r.status} ` : ''}${r.message}`);
      const skipLine = skipped > 0 ? `\n（另有 ${skipped} 個目標設定無效，已略過）` : '';
      if (!failed.length) {
        toast(`✅ 已發送至 ${ok.length} 個頻道${skipLine}`, { type: 'success' });
      } else if (ok.length) {
        toast(`⚠️ 部分發送失敗：成功 ${ok.length}、失敗 ${failed.length}\n${failLines.join('\n')}${skipLine}`, {
          type: 'warn',
          duration: 10000,
        });
      } else {
        toast(`❌ 發送失敗（${failed.length} 個頻道）\n${failLines.join('\n')}${skipLine}`, {
          type: 'error',
          duration: 12000,
        });
      }
    } catch (err) {
      console.error('[X2DC] 發送失敗', err);
      toast(`❌ 發送時發生錯誤：${err.message}`, { type: 'error', duration: 10000 });
    } finally {
      state.inflight.delete(key);
      rerenderAll();
    }
  }

  /* ---------- 設定 / 歷史變更後的統一處理 ---------- */
  function applyConfig(cfg) {
    state.config = cfg;
    rerenderAll();
    onPanelConfigChanged();
  }

  function onHistoryChanged() {
    rerenderAll();
    refreshMaintenancePanel();
  }

  /* =========================================================================
   * 模組 15：Shadow DOM 圖形化設定面板
   * ========================================================================= */
  const TABS = [
    { id: 'destinations', label: '📡 頻道與討論串' },
    { id: 'buttons', label: '🔘 自訂按鈕' },
    { id: 'sync', label: '☁️ 跨電腦同步與備份' },
    { id: 'maintenance', label: '🔄 更新與維護' },
  ];

  const SAMPLE_TWEET = {
    id: '1234567890123456789',
    user: 'XDevelopers',
    authorName: 'X Developers',
    authorHandle: '@XDevelopers',
    text: '這是一則範例推文內容 🚀\n第二行文字',
    imageUrl: '',
    avatarUrl: '',
    isoTime: '',
  };

  // 面板狀態：draft 為「頻道與按鈕」的編輯副本，按下儲存才寫入
  const panel = { open: false, tab: 'destinations', draft: null, dirty: false, showErrors: false, els: {} };

  function field(label, control, { full = false, hint = '', error = null } = {}) {
    return h(
      'div',
      { class: full ? 'field full' : 'field' },
      h('span', { text: label }),
      control,
      hint ? h('p', { class: 'hint', text: hint }) : null,
      error
    );
  }

  function switchControl(labelText, checked, onChange) {
    const input = h('input', { type: 'checkbox', checked: !!checked, 'aria-label': labelText });
    input.addEventListener('change', () => onChange(input.checked));
    return h('label', { class: 'switch' }, input, h('span', { class: 'track' }), h('span', { text: labelText }));
  }

  function revealToggle(input) {
    const btn = h('button', {
      class: 'btn ghost sm',
      type: 'button',
      title: '顯示／隱藏',
      'aria-label': '顯示或隱藏內容',
      text: '👁',
    });
    btn.addEventListener('click', () => {
      input.type = input.type === 'password' ? 'text' : 'password';
    });
    return btn;
  }

  /** 為非同步按鈕加上「處理中」狀態與統一錯誤提示 */
  function bindAsync(btn, busyText, fn) {
    btn.addEventListener('click', async () => {
      if (btn.disabled) return;
      const original = btn.textContent;
      btn.disabled = true;
      btn.textContent = busyText;
      try {
        await fn();
      } catch (err) {
        toast(`❌ ${err.message}`, { type: 'error', duration: 9000 });
      } finally {
        btn.disabled = false;
        btn.textContent = original;
      }
    });
    return btn;
  }

  function insertAtCursor(textarea, text) {
    const start = typeof textarea.selectionStart === 'number' ? textarea.selectionStart : textarea.value.length;
    const end = typeof textarea.selectionEnd === 'number' ? textarea.selectionEnd : start;
    textarea.value = textarea.value.slice(0, start) + text + textarea.value.slice(end);
    const pos = start + text.length;
    textarea.focus();
    textarea.setSelectionRange(pos, pos);
    textarea.dispatchEvent(new Event('input'));
  }

  function openSettings(tab) {
    if (typeof document === 'undefined') return;
    const root = ensureUiRoot();
    if (panel.open) {
      if (tab) switchTab(tab);
      return;
    }
    panel.open = true;
    if (TABS.some((t) => t.id === tab)) panel.tab = tab;
    panel.draft = deepClone(state.config);
    panel.dirty = false;
    panel.showErrors = false;
    panel.els = {};

    const banner = h('div');
    const tabsNav = h('div', { class: 'tabs', role: 'tablist' });
    const body = h('div', { class: 'body', role: 'tabpanel' });
    const dirtyEl = h('span', { class: 'dirty' });
    const dialog = h(
      'div',
      { class: 'dialog', role: 'dialog', 'aria-modal': 'true', 'aria-label': 'Discord 分享設定', tabIndex: -1 },
      h(
        'div',
        { class: 'head' },
        h('h2', { text: '⚙️ Discord 分享設定' }),
        h('span', { class: 'ver', text: `v${LOCAL_VERSION}` }),
        h('button', {
          class: 'icon-btn',
          type: 'button',
          title: '關閉',
          'aria-label': '關閉設定',
          text: '✕',
          onclick: () => closeSettings(),
        })
      ),
      banner,
      tabsNav,
      body,
      h(
        'div',
        { class: 'foot' },
        dirtyEl,
        h('button', { class: 'btn ghost', type: 'button', text: '↩️ 放棄變更', onclick: discardDraft }),
        h('button', { class: 'btn primary', type: 'button', text: '💾 儲存頻道與按鈕設定', onclick: saveDraft })
      )
    );
    const overlay = h('div', { class: 'overlay' }, dialog);
    overlay.addEventListener('mousedown', (e) => {
      if (e.target === overlay) closeSettings();
    });
    overlay.addEventListener('keydown', (e) => {
      if (e.key === 'Escape') {
        e.preventDefault();
        closeSettings();
      }
    });
    TABS.forEach((t) =>
      tabsNav.appendChild(
        h('button', {
          class: 'tab',
          type: 'button',
          role: 'tab',
          dataset: { tab: t.id },
          text: t.label,
          onclick: () => switchTab(t.id),
        })
      )
    );
    root.modalLayer.textContent = '';
    root.modalLayer.appendChild(overlay);
    Object.assign(panel.els, { overlay, dialog, banner, tabsNav, body, dirtyEl });
    renderPanelBanner();
    renderActiveTab();
    updateDirty();
    dialog.focus();
  }

  function closeSettings(force) {
    if (!panel.open) return;
    if (!force && panel.dirty && !window.confirm('有尚未儲存的頻道／按鈕變更，確定要關閉並放棄嗎？')) return;
    panel.open = false;
    panel.dirty = false;
    panel.draft = null;
    panel.els = {};
    if (uiRoot) uiRoot.modalLayer.textContent = '';
  }

  function switchTab(id) {
    if (!TABS.some((t) => t.id === id)) return;
    panel.tab = id;
    renderActiveTab();
  }

  function renderActiveTab() {
    if (!panel.open) return;
    const { tabsNav, body } = panel.els;
    tabsNav.querySelectorAll('.tab').forEach((t) => {
      const active = t.dataset.tab === panel.tab;
      t.classList.toggle('active', active);
      t.setAttribute('aria-selected', active ? 'true' : 'false');
    });
    const scrollTop = body.scrollTop;
    const sameTab = body.dataset.tab === panel.tab;
    body.textContent = '';
    body.dataset.tab = panel.tab;
    delete panel.els.syncStatus;
    delete panel.els.maintenance;
    if (panel.tab === 'destinations') renderDestinationsTab(body);
    else if (panel.tab === 'buttons') renderButtonsTab(body);
    else if (panel.tab === 'sync') renderSyncTab(body);
    else renderMaintenanceTab(body);
    body.scrollTop = sameTab ? scrollTop : 0;
  }

  function markDirty() {
    panel.dirty = true;
    updateDirty();
  }

  function updateDirty() {
    const el = panel.els.dirtyEl;
    if (!el) return;
    el.textContent = panel.dirty ? '● 有尚未儲存的變更' : '所有變更皆已儲存';
    el.classList.toggle('on', panel.dirty);
  }

  function discardDraft() {
    if (panel.dirty && !window.confirm('確定要放棄所有尚未儲存的頻道／按鈕變更？')) return;
    panel.draft = deepClone(state.config);
    panel.dirty = false;
    panel.showErrors = false;
    updateDirty();
    renderActiveTab();
  }

  function saveDraft() {
    const errors = [];
    let firstTab = null;
    panel.draft.destinations.forEach((d, i) => {
      const msgs = Object.values(validateDestination(d));
      if (msgs.length) {
        errors.push(`📡 目標「${str(d.name).trim() || '#' + (i + 1)}」：${msgs.join('、')}`);
        firstTab = firstTab || 'destinations';
      }
    });
    panel.draft.buttons.forEach((b, i) => {
      const msgs = Object.values(validateButton(b));
      if (msgs.length) {
        errors.push(`🔘 按鈕 #${i + 1}「${b.label || b.icon || '未命名'}」：${msgs.join('、')}`);
        firstTab = firstTab || 'buttons';
      }
    });
    if (errors.length) {
      panel.showErrors = true;
      toast(`無法儲存，請修正以下問題：\n${errors.join('\n')}`, { type: 'error', duration: 10000 });
      if (panel.tab !== firstTab) switchTab(firstTab);
      else renderActiveTab();
      return;
    }
    panel.dirty = false;
    panel.showErrors = false;
    try {
      saveConfigFromUser(panel.draft);
    } catch (err) {
      panel.dirty = true;
      updateDirty();
      toast(`❌ 儲存失敗：${err.message}`, { type: 'error' });
      return;
    }
    updateDirty();
    const auth = loadAuth();
    toast(`✅ 設定已儲存${auth.enabled && auth.gistId ? '，正在背景同步至雲端…' : ''}`, { type: 'success' });
  }

  /** 設定在其他分頁、雲端或本頁儲存後被更新時呼叫 */
  function onPanelConfigChanged() {
    if (!panel.open) return;
    if (panel.dirty) {
      toast('⚠️ 設定已在其他分頁或雲端更新；若現在儲存，將以目前面板內容覆蓋。', { type: 'warn', duration: 7000 });
      return;
    }
    panel.draft = deepClone(state.config);
    if (panel.tab !== 'sync') renderActiveTab(); // 同步分頁含使用者輸入中的憑證，不重繪
  }

  function renderPanelBanner() {
    if (!panel.open || !panel.els.banner) return;
    const banner = panel.els.banner;
    banner.textContent = '';
    if (isNewerVersion(state.latestVersion)) {
      banner.appendChild(
        h('button', {
          class: 'banner',
          type: 'button',
          text: `🚀 發現新版本 v${state.latestVersion}，點此立即安裝更新`,
          onclick: openInstallPage,
        })
      );
    }
  }

  /* ---------- 分頁 1：頻道與討論串 ---------- */
  function renderDestinationsTab(body) {
    const draft = panel.draft;
    body.appendChild(
      h('p', {
        class: 'hint',
        style: { 'margin-bottom': '12px' },
        text:
          '在 Discord 頻道「編輯頻道 → 整合 → Webhook」建立並複製網址。若要發送到既有討論串，請在 Discord 開啟「開發者模式」後對討論串按右鍵「複製討論串 ID」；留空則發送至一般頻道。',
      })
    );
    const list = h('div', { class: 'stack' });
    if (!draft.destinations.length) {
      list.appendChild(h('div', { class: 'empty', text: '尚未建立任何目標，點擊下方「➕ 新增目標」開始設定。' }));
    }
    draft.destinations.forEach((d) => list.appendChild(destinationCard(d)));
    const addBtn = h('button', { class: 'btn primary', type: 'button', text: '➕ 新增目標' });
    addBtn.addEventListener('click', () => {
      draft.destinations.push({ id: uid('dst'), name: '', webhookUrl: '', threadId: '' });
      markDirty();
      renderActiveTab();
      const inputs = panel.els.body.querySelectorAll('[data-field="name"]');
      if (inputs.length) {
        inputs[inputs.length - 1].focus();
        inputs[inputs.length - 1].scrollIntoView({ block: 'center' });
      }
    });
    body.append(list, h('div', { class: 'row', style: { 'margin-top': '12px' } }, addBtn));
  }

  function destinationCard(d) {
    const usedBy = panel.draft.buttons.filter((b) => b.destinationIds.includes(d.id)).length;
    const errs = { name: h('div', { class: 'err' }), webhookUrl: h('div', { class: 'err' }), threadId: h('div', { class: 'err' }) };
    const inputs = {};
    const title = h('span', { class: 'card-title', text: d.name || '（未命名目標）' });

    const validate = (forceAll) => {
      const e = validateDestination(d);
      Object.keys(errs).forEach((k) => {
        const show = (forceAll || panel.showErrors || str(d[k]).trim() !== '') && e[k] ? e[k] : '';
        errs[k].textContent = show;
        inputs[k].classList.toggle('invalid', !!show);
      });
      return e;
    };
    const bind = (k, el) => {
      inputs[k] = el;
      el.addEventListener('input', () => {
        d[k] = el.value;
        if (k === 'name') title.textContent = d.name || '（未命名目標）';
        markDirty();
        validate(false);
      });
      return el;
    };

    const nameInput = bind(
      'name',
      h('input', { class: 'input', type: 'text', value: d.name, maxLength: 100, placeholder: '例如：情報主頻道', 'aria-label': '顯示名稱', dataset: { field: 'name' } })
    );
    const urlInput = bind(
      'webhookUrl',
      h('input', { class: 'input', type: 'password', value: d.webhookUrl, placeholder: 'https://discord.com/api/webhooks/…', autocomplete: 'off', spellcheck: 'false', 'aria-label': 'Webhook 網址' })
    );
    const threadInput = bind(
      'threadId',
      h('input', { class: 'input', type: 'text', inputmode: 'numeric', value: d.threadId, placeholder: '留空 = 發送至一般頻道', 'aria-label': '討論串 ID' })
    );

    const testBtn = bindAsync(h('button', { class: 'btn sm success', type: 'button', text: '🔔 測試' }), '⏳ 測試中…', async () => {
      const e = validate(true);
      if (Object.keys(e).length) {
        toast('請先修正此目標的欄位錯誤再測試', { type: 'warn' });
        return;
      }
      const res = await postWebhook(d, {
        content: `🔔 X Share to Discord 連線測試成功！目標：${d.name}`,
        allowed_mentions: { parse: [] },
      });
      if (res.ok) toast(`✅「${d.name}」測試訊息已送出`, { type: 'success' });
      else toast(`❌「${d.name}」測試失敗：${res.status ? `HTTP ${res.status} ` : ''}${res.message}`, { type: 'error', duration: 9000 });
    });

    const delBtn = h('button', { class: 'btn sm danger', type: 'button', text: '🗑️ 刪除' });
    delBtn.addEventListener('click', () => {
      const name = d.name || '未命名目標';
      const msg = usedBy
        ? `「${name}」目前被 ${usedBy} 顆按鈕使用，刪除後會自動解除綁定。確定刪除？`
        : `確定刪除「${name}」？`;
      if (!window.confirm(msg)) return;
      panel.draft.destinations = panel.draft.destinations.filter((x) => x.id !== d.id);
      panel.draft.buttons.forEach((b) => {
        b.destinationIds = b.destinationIds.filter((id) => id !== d.id);
      });
      markDirty();
      renderActiveTab();
    });

    const card = h(
      'div',
      { class: 'card' },
      h('div', { class: 'card-head' }, title, usedBy ? h('span', { class: 'hint', text: `被 ${usedBy} 顆按鈕使用` }) : null, testBtn, delBtn),
      h(
        'div',
        { class: 'grid' },
        field('顯示名稱', nameInput, { error: errs.name }),
        field('討論串 Thread ID（選填）', threadInput, { error: errs.threadId }),
        field('Webhook 網址', h('div', { class: 'with-btn' }, urlInput, revealToggle(urlInput)), {
          full: true,
          error: errs.webhookUrl,
          hint: 'Webhook 網址等同發文權杖，請勿外流；此欄預設遮蔽顯示。',
        })
      )
    );
    validate(false);
    return card;
  }

  /* ---------- 分頁 2：自訂按鈕 ---------- */
  function describeSample(button) {
    const payload = buildPayload(button, SAMPLE_TWEET);
    if (button.shareStyle !== 'embed') return payload.content;
    const e = payload.embeds[0];
    return `${payload.content ? payload.content + '\n' : ''}┃ [Embed 卡片] ${e.author.name}\n┃ ${str(e.description).replace(/\n/g, '\n┃ ')}`;
  }

  function renderButtonsTab(body) {
    const draft = panel.draft;
    body.appendChild(
      h('p', {
        class: 'hint',
        style: { 'margin-bottom': '12px' },
        text:
          '按鈕會出現在每則貼文底部互動列的最右側。link 模式發送文字與預覽連結（推薦 {fx_url}，Discord 可正常展開多圖與影片）；embed 模式發送 Discord 卡片，模板內容會作為卡片上方訊息，可留空。',
      })
    );
    const list = h('div', { class: 'stack' });
    if (!draft.buttons.length) {
      list.appendChild(h('div', { class: 'empty', text: '目前沒有任何按鈕，點擊下方「➕ 新增按鈕」建立。' }));
    }
    draft.buttons.forEach((b, i) => list.appendChild(buttonCard(b, i, draft.buttons.length)));
    const addBtn = h('button', { class: 'btn primary', type: 'button', text: '➕ 新增按鈕' });
    addBtn.addEventListener('click', () => {
      const nb = createButton(draft.buttons.length);
      nb.label = `按鈕 ${draft.buttons.length + 1}`;
      draft.buttons.push(nb);
      markDirty();
      renderActiveTab();
      panel.els.body.scrollTop = panel.els.body.scrollHeight;
    });
    body.append(list, h('div', { class: 'row', style: { 'margin-top': '12px' } }, addBtn));
  }

  function moveButton(index, delta) {
    const arr = panel.draft.buttons;
    const j = index + delta;
    if (j < 0 || j >= arr.length) return;
    [arr[index], arr[j]] = [arr[j], arr[index]];
    arr.forEach((b, i) => (b.order = i));
    markDirty();
    renderActiveTab();
  }

  function buttonCard(b, index, total) {
    const previewWrap = h('span', { class: 'preview', title: '左：一般狀態／右：已發送狀態' });
    const sampleEl = h('pre', { class: 'sample' });
    const titleEl = h('span', { class: 'card-title' });
    const errs = { icon: h('div', { class: 'err' }), accentColor: h('div', { class: 'err' }), messageTemplate: h('div', { class: 'err' }) };
    const embedHint = h('p', { class: 'hint' });
    let card = null;

    const refresh = () => {
      previewWrap.textContent = '';
      const dests = resolveDestinations(b, panel.draft);
      previewWrap.append(
        buildButtonElement(b, { unbound: !dests.length, title: buttonTitle(b, dests, false) }),
        buildButtonElement(b, { sent: true, title: buttonTitle(b, dests, true) })
      );
      titleEl.textContent = `#${index + 1}　${b.label || b.icon || '（未命名按鈕）'}`;
      sampleEl.textContent = describeSample(b);
      const e = validateButton(b);
      Object.keys(errs).forEach((k) => (errs[k].textContent = e[k] || ''));
      embedHint.textContent =
        b.shareStyle === 'embed' && /\{(fx_url|vx_url)\}/.test(b.messageTemplate)
          ? '提示：embed 模式下模板若含 {fx_url}/{vx_url}，Discord 會同時顯示預覽卡片與自訂卡片，可考慮清空模板。'
          : '';
      if (card) card.classList.toggle('off', !b.enabled);
    };
    const changed = () => {
      markDirty();
      refresh();
    };

    // 標頭：啟用開關、排序、刪除
    const upBtn = h('button', { class: 'btn ghost sm', type: 'button', text: '↑', title: '上移', 'aria-label': '上移', disabled: index === 0 });
    const downBtn = h('button', { class: 'btn ghost sm', type: 'button', text: '↓', title: '下移', 'aria-label': '下移', disabled: index === total - 1 });
    upBtn.addEventListener('click', () => moveButton(index, -1));
    downBtn.addEventListener('click', () => moveButton(index, 1));
    const delBtn = h('button', { class: 'btn danger sm', type: 'button', text: '🗑️ 刪除' });
    delBtn.addEventListener('click', () => {
      if (!window.confirm(`確定刪除按鈕「${b.label || b.icon || '未命名'}」？`)) return;
      panel.draft.buttons = panel.draft.buttons.filter((x) => x.id !== b.id);
      panel.draft.buttons.forEach((x, i) => (x.order = i));
      markDirty();
      renderActiveTab();
    });

    // 欄位
    const iconInput = h('input', { class: 'input', type: 'text', value: b.icon, maxLength: 16, placeholder: '📌', 'aria-label': '圖示' });
    iconInput.addEventListener('input', () => {
      b.icon = iconInput.value;
      changed();
    });
    const labelInput = h('input', { class: 'input', type: 'text', value: b.label, maxLength: 40, placeholder: '主群', 'aria-label': '按鈕文字' });
    labelInput.addEventListener('input', () => {
      b.label = labelInput.value;
      changed();
    });

    const colorPicker = h('input', { type: 'color', value: normalizeHex(b.accentColor).toLowerCase(), 'aria-label': '選擇顏色' });
    const colorText = h('input', { class: 'input', type: 'text', value: b.accentColor, maxLength: 7, 'aria-label': 'HEX 顏色' });
    colorPicker.addEventListener('input', () => {
      b.accentColor = colorPicker.value.toUpperCase();
      colorText.value = b.accentColor;
      colorText.classList.remove('invalid');
      changed();
    });
    colorText.addEventListener('input', () => {
      b.accentColor = colorText.value.trim();
      const valid = isHexColor(b.accentColor);
      colorText.classList.toggle('invalid', !valid);
      if (valid) colorPicker.value = normalizeHex(b.accentColor).toLowerCase();
      changed();
    });

    const styleSelect = h(
      'select',
      { class: 'input', 'aria-label': '分享模式' },
      h('option', { value: 'link', text: 'link：純文字／預覽連結', selected: b.shareStyle === 'link' }),
      h('option', { value: 'embed', text: 'embed：Discord Rich Embed 卡片', selected: b.shareStyle === 'embed' })
    );
    styleSelect.addEventListener('change', () => {
      b.shareStyle = styleSelect.value === 'embed' ? 'embed' : 'link';
      changed();
    });

    const templateInput = h('textarea', { class: 'input', rows: 3, value: b.messageTemplate, spellcheck: 'false', 'aria-label': '訊息模板' });
    templateInput.addEventListener('input', () => {
      b.messageTemplate = templateInput.value;
      changed();
    });
    const chips = h(
      'div',
      { class: 'chips' },
      TEMPLATE_VARS.map((v) => {
        const chip = h('button', { class: 'chip', type: 'button', title: v.label, text: `{${v.key}}` });
        chip.addEventListener('click', () => insertAtCursor(templateInput, `{${v.key}}`));
        return chip;
      })
    );

    let destControl;
    if (!panel.draft.destinations.length) {
      const goBtn = h('button', { class: 'btn sm primary', type: 'button', text: '前往建立目標' });
      goBtn.addEventListener('click', () => switchTab('destinations'));
      destControl = h('div', { class: 'row' }, h('span', { class: 'hint', text: '尚未建立任何頻道目標。' }), goBtn);
    } else {
      destControl = h(
        'div',
        { class: 'checks' },
        panel.draft.destinations.map((d) => {
          const cb = h('input', { type: 'checkbox', checked: b.destinationIds.includes(d.id) });
          cb.addEventListener('change', () => {
            const set = new Set(b.destinationIds);
            if (cb.checked) set.add(d.id);
            else set.delete(d.id);
            // 依目標池順序保存，確保顯示穩定
            b.destinationIds = panel.draft.destinations.filter((x) => set.has(x.id)).map((x) => x.id);
            changed();
          });
          return h('label', { class: 'check' }, cb, h('span', { text: d.name || '（未命名目標）' }), d.threadId ? h('span', { class: 'hint', text: '🧵' }) : null);
        })
      );
    }

    card = h(
      'div',
      { class: b.enabled ? 'card' : 'card off' },
      h(
        'div',
        { class: 'card-head' },
        previewWrap,
        titleEl,
        switchControl('啟用', b.enabled, (v) => {
          b.enabled = v;
          changed();
        }),
        upBtn,
        downBtn,
        delBtn
      ),
      h(
        'div',
        { class: 'grid' },
        field('圖示（Emoji 或短符號）', iconInput, { error: errs.icon }),
        field('按鈕文字', labelInput),
        field(
          '外觀',
          switchControl('僅顯示圖示（建議，最貼合原生互動列）', b.iconOnly, (v) => {
            b.iconOnly = v;
            changed();
          })
        ),
        field('強調色', h('div', { class: 'color-row' }, colorPicker, colorText), { error: errs.accentColor }),
        field('分享模式', styleSelect),
        field('發送目標（可複選，單鍵多發）', destControl, { full: true }),
        field('訊息模板（點擊變數膠囊插入）', h('div', { class: 'stack', style: { gap: '6px' } }, chips, templateInput), {
          full: true,
          error: errs.messageTemplate,
        }),
        field('範例輸出', h('div', { class: 'stack', style: { gap: '6px' } }, sampleEl, embedHint), { full: true })
      )
    );
    refresh();
    return card;
  }

  /* ---------- 分頁 3：跨電腦同步與備份 ---------- */
  function refreshSyncPanel() {
    if (!panel.open || !panel.els.syncStatus) return;
    const { dot, text, last } = panel.els.syncStatus;
    const auth = loadAuth();
    const s = state.syncStatus;
    dot.className = `dot ${s.level === 'ok' ? 'ok' : s.level === 'error' ? 'error' : s.level === 'busy' ? 'busy' : ''}`;
    const mode = auth.enabled && auth.gistId ? `自動同步：開啟${auth.passphrase ? '（AES-GCM 加密）' : '（未加密）'}` : '自動同步：關閉';
    text.textContent = `${mode}｜${s.message}`;
    last.textContent = `上次同步：${formatDateTime(auth.lastSyncedAt)}`;
  }

  function parseImportedConfig(text) {
    const obj = safeJsonParse(str(text).trim());
    if (!obj || typeof obj !== 'object') throw new Error('不是有效的 JSON');
    let candidate = obj;
    if (obj.version === 1 && 'encrypted' in obj) {
      if (obj.encrypted) throw new Error('這是加密的同步資料，請改用「連線碼綁定」或「強制從雲端覆寫」');
      candidate = obj.data;
    }
    if (!candidate || (!Array.isArray(candidate.destinations) && !Array.isArray(candidate.buttons))) {
      throw new Error('JSON 中找不到 destinations 或 buttons 欄位');
    }
    return normalizeConfig(candidate);
  }

  function importConfigText(text) {
    const cfg = parseImportedConfig(text);
    const msg = `將匯入 ${cfg.destinations.length} 個目標、${cfg.buttons.length} 顆按鈕，並覆寫目前所有頻道與按鈕設定。確定匯入？`;
    if (!window.confirm(msg)) return false;
    panel.dirty = false;
    saveConfigFromUser(cfg);
    updateDirty();
    toast('📥 設定已匯入', { type: 'success' });
    return true;
  }

  function ensureNoDraft(actionName) {
    if (panel.dirty) throw new Error(`尚有未儲存的頻道／按鈕變更，請先按底部「💾 儲存」再${actionName}`);
  }

  function renderSyncTab(body) {
    const auth = loadAuth();
    const dot = h('span', { class: 'dot' });
    const text = h('span', { style: { flex: '1' } });
    const last = h('span', { class: 'hint' });
    panel.els.syncStatus = { dot, text, last };

    const tokenInput = h('input', { class: 'input', type: 'password', value: auth.githubToken, placeholder: 'ghp_… 或 github_pat_…', autocomplete: 'off', spellcheck: 'false', 'aria-label': 'GitHub Token' });
    const gistInput = h('input', { class: 'input', type: 'text', value: auth.gistId, placeholder: '建立 Gist 後自動填入', autocomplete: 'off', spellcheck: 'false', 'aria-label': 'Gist ID' });
    const passInput = h('input', { class: 'input', type: 'password', value: auth.passphrase, placeholder: '留空則不加密（仍為私密 Gist）', autocomplete: 'new-password', 'aria-label': '加密密碼' });

    const readForm = (overrides) =>
      Object.assign(
        { githubToken: tokenInput.value.trim(), gistId: gistInput.value.trim(), passphrase: passInput.value, enabled: loadAuth().enabled },
        overrides || {}
      );
    const commitForm = (overrides) => {
      const f = readForm(overrides);
      if (f.gistId && !/^[0-9a-fA-F]{8,64}$/.test(f.gistId)) throw new Error('Gist ID 格式錯誤（應為英數十六進位字串）');
      return saveAuth(f);
    };

    const enabledSwitch = switchControl('啟用自動雙向同步', auth.enabled, (v) => {
      try {
        const a = commitForm({ enabled: v });
        if (v && (!a.githubToken || !a.gistId)) toast('已開啟自動同步，但尚未設定 Token 或 Gist ID', { type: 'warn' });
        else toast(v ? '☁️ 已開啟自動同步' : '已關閉自動同步', { type: 'info' });
      } catch (err) {
        toast(`❌ ${err.message}`, { type: 'error' });
      }
    });

    const saveBtn = h('button', { class: 'btn primary', type: 'button', text: '💾 儲存同步設定' });
    saveBtn.addEventListener('click', () => {
      try {
        commitForm();
        toast('✅ 同步設定已儲存', { type: 'success' });
      } catch (err) {
        toast(`❌ ${err.message}`, { type: 'error' });
      }
    });

    const createBtn = bindAsync(h('button', { class: 'btn success', type: 'button', text: '☁️ 一鍵建立私密 Gist' }), '⏳ 建立中…', async () => {
      ensureNoDraft('建立 Gist');
      const f = readForm();
      if (!f.githubToken) throw new Error('請先填入 GitHub Token（僅需 gist 權限）');
      if (f.gistId && !window.confirm('目前已設定 Gist ID，確定要另外建立一個新的私密 Gist 並改用它嗎？')) return;
      const id = await createSyncGist(f.githubToken, f.passphrase);
      gistInput.value = id;
      renderActiveTab(); // 重繪以同步「自動同步」開關狀態
      toast('☁️ 已建立私密 Gist 並啟用自動同步！可按「📋 複製跨裝置同步連線碼」到其他電腦綁定。', { type: 'success', duration: 8000 });
    });

    const pushBtn = bindAsync(h('button', { class: 'btn', type: 'button', text: '⬆️ 強制推送本機設定至雲端' }), '⏳ 推送中…', async () => {
      ensureNoDraft('推送');
      commitForm();
      await syncPush();
    });

    const pullBtn = bindAsync(h('button', { class: 'btn', type: 'button', text: '⬇️ 強制從雲端覆寫本機' }), '⏳ 拉取中…', async () => {
      commitForm();
      if (!window.confirm('將以雲端設定完全覆寫本機的頻道與按鈕設定（含尚未儲存的編輯），確定繼續？')) return;
      panel.dirty = false;
      updateDirty();
      await syncPull({ force: true });
    });

    const copyCodeBtn = bindAsync(h('button', { class: 'btn', type: 'button', text: '📋 複製跨裝置同步連線碼' }), '⏳ 處理中…', async () => {
      const a = commitForm();
      requireAuth(a);
      const code = encodeConnectionCode(a);
      if (await copyText(code)) {
        toast('📋 已複製連線碼。連線碼內含 GitHub Token 與加密密碼，請當作密碼保管，勿公開分享。', { type: 'success', duration: 8000 });
      } else {
        window.prompt('自動複製失敗，請手動複製以下連線碼：', code);
      }
    });

    const unbindBtn = h('button', { class: 'btn danger', type: 'button', text: '🔌 停用並清除同步憑證' });
    unbindBtn.addEventListener('click', () => {
      if (!window.confirm('將停用自動同步並清除本機儲存的 Token、Gist ID 與加密密碼（雲端 Gist 不會被刪除）。確定？')) return;
      saveAuth({ enabled: false, githubToken: '', gistId: '', passphrase: '', lastSyncedAt: 0 });
      setSyncStatus('idle', '已清除同步憑證');
      renderActiveTab();
    });

    const codeInput = h('textarea', { class: 'input', rows: 3, placeholder: '貼上 x2dc_sync_v1: 開頭的連線碼', spellcheck: 'false', 'aria-label': '跨裝置同步連線碼' });
    const bindBtn = bindAsync(h('button', { class: 'btn primary', type: 'button', text: '🔗 綁定並同步' }), '⏳ 綁定中…', async () => {
      const code = codeInput.value.trim();
      if (!code) throw new Error('請先貼上連線碼');
      decodeConnectionCode(code); // 先驗證格式，錯誤時不改動任何設定
      if (!window.confirm('綁定後將立即以雲端設定覆寫本機的頻道與按鈕設定，確定繼續？')) return;
      panel.dirty = false;
      updateDirty();
      await bindWithConnectionCode(code);
      const a = loadAuth();
      tokenInput.value = a.githubToken;
      gistInput.value = a.gistId;
      passInput.value = a.passphrase;
      codeInput.value = '';
      renderActiveTab();
      toast('🔗 綁定成功，已啟用自動同步', { type: 'success' });
    });

    // 離線備份
    const importArea = h('textarea', { class: 'input', rows: 4, placeholder: '貼上先前匯出的設定 JSON', spellcheck: 'false', 'aria-label': '匯入設定 JSON' });
    const copyJsonBtn = bindAsync(h('button', { class: 'btn', type: 'button', text: '📋 複製設定 JSON' }), '⏳ 複製中…', async () => {
      const json = JSON.stringify(state.config, null, 2);
      if (await copyText(json)) toast('📋 已複製設定 JSON（內含 Webhook 網址，請妥善保管）', { type: 'success' });
      else throw new Error('複製失敗，請改用「下載設定 JSON」');
    });
    const downloadBtn = h('button', { class: 'btn', type: 'button', text: '💾 下載設定 JSON' });
    downloadBtn.addEventListener('click', () => {
      const d = new Date();
      const stamp = `${d.getFullYear()}${String(d.getMonth() + 1).padStart(2, '0')}${String(d.getDate()).padStart(2, '0')}`;
      downloadText(`x2dc-config-${stamp}.json`, JSON.stringify(state.config, null, 2));
    });
    const importBtn = h('button', { class: 'btn primary', type: 'button', text: '📥 匯入貼上的 JSON' });
    importBtn.addEventListener('click', () => {
      try {
        if (importConfigText(importArea.value)) importArea.value = '';
      } catch (err) {
        toast(`❌ 匯入失敗：${err.message}`, { type: 'error' });
      }
    });
    const fileInput = h('input', { type: 'file', accept: '.json,application/json', style: { display: 'none' } });
    fileInput.addEventListener('change', async () => {
      const file = fileInput.files && fileInput.files[0];
      fileInput.value = '';
      if (!file) return;
      try {
        if (file.size > 2 * 1024 * 1024) throw new Error('檔案過大（上限 2MB）');
        importConfigText(await file.text());
      } catch (err) {
        toast(`❌ 匯入失敗：${err.message}`, { type: 'error' });
      }
    });
    const uploadBtn = h('button', { class: 'btn', type: 'button', text: '📂 選擇 JSON 檔匯入' });
    uploadBtn.addEventListener('click', () => fileInput.click());

    body.append(
      h(
        'div',
        { class: 'stack' },
        h('div', { class: 'status' }, dot, text, last),
        h(
          'div',
          { class: 'card' },
          h('h3', { class: 'section-title', text: '☁️ GitHub Secret Gist 自動雙向同步' }),
          h(
            'p',
            { class: 'hint', style: { 'margin-bottom': '10px' } },
            '請建立僅具 gist 權限的 GitHub Personal Access Token（',
            h('a', { href: TOKEN_CREATE_URL, target: '_blank', rel: 'noopener noreferrer', text: '點此快速建立' }),
            '）。儲存頻道／按鈕設定時會自動推送；每次開啟 X 會自動拉取較新的雲端設定（3 分鐘節流）。'
          ),
          h(
            'div',
            { class: 'grid' },
            field('GitHub Token', h('div', { class: 'with-btn' }, tokenInput, revealToggle(tokenInput)), { full: true }),
            field('Gist ID', gistInput),
            field('AES-GCM 加密密碼（選填）', h('div', { class: 'with-btn' }, passInput, revealToggle(passInput)), {
              hint: '變更密碼後請按「⬆️ 強制推送」重新加密，並重新複製連線碼給其他電腦。',
            }),
            field('自動同步', enabledSwitch, { full: true })
          ),
          h('div', { class: 'row', style: { 'margin-top': '12px' } }, saveBtn, createBtn, copyCodeBtn),
          h('div', { class: 'row', style: { 'margin-top': '8px' } }, pushBtn, pullBtn, unbindBtn)
        ),
        h(
          'div',
          { class: 'card' },
          h('h3', { class: 'section-title', text: '🔗 貼上連線碼快速綁定（新電腦用）' }),
          h('p', { class: 'hint', style: { 'margin-bottom': '10px' }, text: '在已設定好的電腦按「📋 複製跨裝置同步連線碼」，貼到這裡即可自動取得全部頻道與按鈕設定。' }),
          codeInput,
          h('div', { class: 'row', style: { 'margin-top': '8px' } }, bindBtn)
        ),
        h(
          'div',
          { class: 'card' },
          h('h3', { class: 'section-title', text: '💾 離線 JSON 備份' }),
          h('div', { class: 'warnbox', style: { 'margin-bottom': '10px' }, text: '⚠️ 匯出的 JSON 含 Webhook 網址（等同發文權限），請妥善保管，勿上傳到公開位置。' }),
          h('div', { class: 'row', style: { 'margin-bottom': '10px' } }, copyJsonBtn, downloadBtn, uploadBtn, fileInput),
          importArea,
          h('div', { class: 'row', style: { 'margin-top': '8px' } }, importBtn)
        )
      )
    );
    refreshSyncPanel();
  }

  /* ---------- 分頁 4：更新與維護 ---------- */
  function refreshMaintenancePanel() {
    if (!panel.open || !panel.els.maintenance) return;
    const { latestEl, histEl } = panel.els.maintenance;
    const v = state.latestVersion;
    latestEl.textContent = v ? `v${v}${isNewerVersion(v) ? '（有新版本可更新）' : '（已是最新）'}` : '尚未檢查';
    histEl.textContent = `${state.historyArr.length} / ${HISTORY_LIMIT} 筆`;
  }

  function renderMaintenanceTab(body) {
    const latestEl = h('dd');
    const histEl = h('dd');
    panel.els.maintenance = { latestEl, histEl };

    const checkBtn = bindAsync(h('button', { class: 'btn primary', type: 'button', text: '🔄 立即檢查程式碼更新' }), '⏳ 檢查中…', () =>
      checkForUpdate({ manual: true })
    );
    const reinstallBtn = h('button', { class: 'btn', type: 'button', text: '📥 開啟安裝頁（重新安裝最新版）' });
    reinstallBtn.addEventListener('click', openInstallPage);
    const clearBtn = h('button', { class: 'btn danger', type: 'button', text: '🗑️ 清除發送歷史標記' });
    clearBtn.addEventListener('click', () => {
      if (!window.confirm('確定清除所有「已發送」標記？（不會影響 Discord 上已發送的訊息）')) return;
      clearHistory();
      toast('🗑️ 已清除發送歷史標記', { type: 'success' });
    });

    const link = (href) => h('a', { class: 'link', href, target: '_blank', rel: 'noopener noreferrer', text: href });

    body.append(
      h(
        'div',
        { class: 'stack' },
        h(
          'div',
          { class: 'card' },
          h('h3', { class: 'section-title', text: '📦 程式版本' }),
          h(
            'dl',
            { class: 'kv' },
            h('dt', { text: '目前版本' }),
            h('dd', { text: `v${LOCAL_VERSION}` }),
            h('dt', { text: '遠端最新版本' }),
            latestEl,
            h('dt', { text: 'GitHub 儲存庫' }),
            h('dd', null, link(REPO_URL)),
            h('dt', { text: '問題回報' }),
            h('dd', null, link(ISSUES_URL))
          ),
          h('p', { class: 'hint', style: { margin: '10px 0' }, text: '油猴會依 @updateURL 在背景自動更新；本腳本另外每 30 分鐘主動檢查一次，發現新版會在右下角提示。' }),
          h('div', { class: 'row' }, checkBtn, reinstallBtn)
        ),
        h(
          'div',
          { class: 'card' },
          h('h3', { class: 'section-title', text: '🧾 已發送歷史' }),
          h('dl', { class: 'kv' }, h('dt', { text: '已記錄筆數' }), histEl),
          h('p', { class: 'hint', style: { margin: '10px 0' }, text: `成功發送的「貼文 × 按鈕」會以 ✓ 角標標示，最多保留最近 ${HISTORY_LIMIT} 筆（先進先出）。` }),
          h('div', { class: 'row' }, clearBtn)
        )
      )
    );
    refreshMaintenancePanel();
  }

  /* =========================================================================
   * 模組 16：啟動流程
   * ========================================================================= */
  function registerMenus() {
    if (typeof GM_registerMenuCommand !== 'function') return;
    GM_registerMenuCommand('⚙️ Discord 分享設定', () => openSettings());
    GM_registerMenuCommand('☁️ 立即從雲端同步', () => {
      const a = loadAuth();
      if (!a.githubToken || !a.gistId) {
        toast('尚未設定雲端同步，請先完成同步設定', { type: 'warn' });
        openSettings('sync');
        return;
      }
      syncPull({}).catch((err) => toast(`☁️ 同步失敗：${err.message}`, { type: 'error', duration: 8000 }));
    });
    GM_registerMenuCommand('🔄 檢查程式碼更新', () => {
      checkForUpdate({ manual: true }).catch((err) => toast(`無法檢查更新：${err.message}`, { type: 'error' }));
    });
    GM_registerMenuCommand('🩺 診斷按鈕注入', diagnoseInjection);
  }

  /** 其他分頁或雲端同步寫入設定時，所有開啟中的 X 分頁即時重繪（本分頁的寫入已直接套用，略過） */
  function registerValueListeners() {
    if (typeof GM_addValueChangeListener !== 'function') return;
    GM_addValueChangeListener(KEY.CONFIG, (name, oldValue, newValue, remote) => {
      if (!remote) return;
      applyConfig(newValue ? normalizeConfig(newValue) : defaultConfig());
    });
    GM_addValueChangeListener(KEY.HISTORY, (name, oldValue, newValue, remote) => {
      if (!remote) return;
      setHistoryState(Array.isArray(newValue) ? newValue.filter((x) => typeof x === 'string') : []);
      onHistoryChanged();
    });
    GM_addValueChangeListener(KEY.SYNC, (name, oldValue, newValue, remote) => {
      if (remote) refreshSyncPanel();
    });
  }

  function boot() {
    state.config = loadConfig();
    setHistoryState(loadHistory());
    // 各步驟獨立容錯：任一步失敗都不影響按鈕注入
    const steps = [
      ['樣式', ensurePageStyle],
      ['UI 根節點', ensureUiRoot],
      ['選單', registerMenus],
      ['貼文監聽', startObserver],
      ['跨分頁同步', registerValueListeners],
    ];
    steps.forEach(([name, fn]) => {
      try {
        fn();
      } catch (err) {
        state.lastError = `${name}：${err && err.message}`;
        console.error(`[X2DC] 啟動步驟「${name}」失敗`, err);
      }
    });
    console.info(`[X2DC] X Share to Discord v${LOCAL_VERSION} 已啟動`);
    setTimeout(() => {
      checkForUpdate().catch((err) => console.warn('[X2DC] 檢查更新失敗', err));
      autoPull();
    }, 2000);
    document.addEventListener('visibilitychange', () => {
      if (document.visibilityState === 'visible') autoPull();
    });
  }

  // 測試掛鉤：僅在無油猴環境（Node 單元測試，無 GM_info）時生效；
  // 在油猴中永遠停用，避免 X 頁面腳本偽造此全域變數竊取設定或停用腳本
  const testHook =
    typeof GM_info === 'undefined' && typeof globalThis !== 'undefined' ? globalThis.__X2DC_TEST_HOOK__ : undefined;
  if (typeof testHook === 'function') {
    const result = testHook({
      state, compareSemver, parseSemver, truncateToLength, renderTemplate, renderWithinLimit, buildTemplateVars,
      buildPayload, isValidWebhookUrl, isValidThreadId, validateDestination, validateButton, normalizeConfig,
      defaultConfig, normalizeHex, hexToRgba, bytesToBase64, base64ToBytes, utf8ToBase64, base64ToUtf8,
      buildSyncEnvelope, openSyncEnvelope, encodeConnectionCode, decodeConnectionCode, parseRetryAfterMs,
      describeDiscordError, postWebhook, isInQuote, snowflakeToIso, findActionBar, extractStatusInfo, extractTweetData,
      openSettings, closeSettings, syncPull, syncPush, checkForUpdate, parseImportedConfig,
    });
    if (result === 'skip-boot') return;
  }

  if (typeof document === 'undefined') return;
  if (document.body) boot();
  else document.addEventListener('DOMContentLoaded', boot, { once: true });
})();
