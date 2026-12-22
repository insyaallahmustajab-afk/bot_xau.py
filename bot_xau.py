#!/usr/bin/env python3
"""
XAU Sniper Compass v2.2 - Presisi Exness MT5 (XAUUSDc Standard Cent)
Upgrade Gabungan v2.1 + Panduan XAU Scalping Master v8.2:
- 4 Metode Utama: Garis Sakti H4 Carry-Over, SnD Fresh+BOS & Diskon/Premium, Volume Profile POC, Sniper Momentum M5
- Peta 2 Sisi Wajib (Dual-Side Map: BUY & SELL Sekaligus) + Status WAIT & SEE di area MIDDLE
- Deteksi Matematis 3 Garis Batas M30 (UPPER / ATAP, MIDDLE / TENGAH TP1, LOWER / LANTAI)
- Deteksi Pola Huruf "W" (Konfirmasi BUY M5) & Pola Huruf "M" (Konfirmasi SELL M5) + visual zig-zag & lingkaran ENTRY
- Batas Rugi Harian Mutlak (Maksimal 2x SL per hari hingga esok hari) + 2x SL beruntun 3 jam
- Filter Rollover Spread Exness (04:00 - 06:00 WIB) & News Merah USD (-30 s/d +30 menit)
- Perintah Telegram: /saldo <usc>, /kalibrasi <mt5>, /offset <angka>, /diag, /rekap, /mingguan, /tes
- Sinkronisasi Exness MT5, filter_wick_spikes() khusus struktur (harga asli untuk SL/tracking),
  auto_check_open_signals() (OPEN -> TP1_BEP -> TP2/BEP/SL/EXPIRED 12 jam), Single-Layer Guard 4 jam.
"""

import copy
import html
import json
import math
import os
import re
import sys
import time
import traceback
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np
import pandas as pd
import requests

# ============================ KONFIGURASI ============================
BOT_VERSION = "v2.2"
BUILD = "2026-12-22a"
BOT_NAME = "✦ 𝗫𝗔𝗨 𝗦𝗡𝗜𝗣𝗘𝗥 𝗖𝗢𝗠𝗣𝗔𝗦𝗦 ✦ v2.2"
WIB = ZoneInfo("Asia/Jakarta")
NY = ZoneInfo("America/New_York")
LONDON = ZoneInfo("Europe/London")

TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN") or ""
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID") or ""
GEMINI_KEYS = [k for k in [
    os.getenv("GEMINI_KEY_1") or "",
    os.getenv("GEMINI_KEY_2") or "",
    os.getenv("GEMINI_KEY_3") or "",
] if k]

BASE_DIR = os.path.dirname(os.path.abspath(__file__))

def read_twelvedata_keys():
    raw = os.getenv("TWELVEDATA_API_KEY") or ""
    if not raw:
        try:
            with open(os.path.join(BASE_DIR, "twelvedata.txt"), encoding="utf-8") as fh:
                raw = fh.read()
        except OSError:
            raw = ""
    return [k for k in re.split(r"[\s,;]+", raw) if k]

TWELVEDATA_KEYS = read_twelvedata_keys()
MAX_DIFF_USD = float(os.getenv("MAX_DIFF_USD") or 5.0)
MAX_AGE_MIN = float(os.getenv("MAX_AGE_MIN") or 8)

H4_RESAMPLE_OFFSET = os.getenv("H4_RESAMPLE_OFFSET") or "0h"

GEMINI_MODELS = ["gemini-2.5-flash", "gemini-2.0-flash"]
DEFAULT_BROKER_OFFSET = float(os.getenv("BROKER_OFFSET") or os.getenv("BROKER_PRICE_OFFSET") or 0.0)
LOOP_MIN = float(os.getenv("LOOP_MINUTES") or 335)
STATE_FILE = os.path.join(BASE_DIR, "state", "state.json")
NEWS_URL = "https://nfs.faireconomy.media/ff_calendar_thisweek.json"

MIN_SL, MAX_SL = 3.0, 8.0
ZONE_WIDTH = 2.0
ZONE_WIDTH_POC = 1.25
MERGE = 2.0
MAX_PLAN_DIST = 12.0
MINUTES = {"5m": 5, "30m": 30, "1h": 60}
BUF = 0.3
TF_PLAN = {"5m": (3000, 0), "30m": (1500, 300), "1h": (1500, 300)}
FRAMES, FRAME_TS = {}, {}
KEYPOS = 0
REF = {"ts": 0.0, "val": None}
PRICE_COLS = ["Open", "High", "Low", "Close"]

MAX_SIGNALS_PER_DAY = 13
MAX_DAILY_SL = 2
MIN_SCORE = 4
CENT_BALANCE_USC = float(os.getenv("CENT_BALANCE_USC") or 1250.0)
RISK_PCT_MIN, RISK_PCT_MAX = 0.01, 0.02

SIGNAL_COOLDOWN_SEC = 3600
ACTIVE_SIGNAL_WINDOW_SEC = 4 * 3600
CALIBRATE_MAX_AGE_MIN = 20
TRACK_MAX_HOURS = 12

SYMBOL_WARNING = (
    "⚠️ <b>PERHATIAN SIMBOL:</b> Lot dihitung KHUSUS untuk <b>XAUUSDc</b> "
    "(Exness Standard Cent, 1 lot = 1 oz). JANGAN eksekusi di <b>XAUUSDm</b> atau pair lain, "
    "ukuran lot akan salah."
)

# ============================ HELPER ================================
def mask(text):
    out = str(text)
    for secret in [TELEGRAM_TOKEN, *GEMINI_KEYS, *TWELVEDATA_KEYS]:
        if secret:
            out = out.replace(secret, "***")
    return out

def log(level, msg):
    print(f"[{level}] {datetime.now(WIB):%H:%M:%S} {mask(msg)}", flush=True)

try:
    pd.Timedelta(H4_RESAMPLE_OFFSET)
except Exception:
    log("WARN", f"H4_RESAMPLE_OFFSET '{H4_RESAMPLE_OFFSET}' tidak valid, dipakai '0h'")
    H4_RESAMPLE_OFFSET = "0h"

def num(value, default=np.nan):
    try:
        x = float(value)
        return x if np.isfinite(x) else default
    except (TypeError, ValueError):
        return default

def fmt(price):
    return f"{price:,.2f}"

def esc(text, limit=300):
    return html.escape(str(text or "-")[:limit])

def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as fh:
            data = json.load(fh)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}

def save_state(state):
    os.makedirs(os.path.dirname(STATE_FILE), exist_ok=True)
    with open(STATE_FILE, "w", encoding="utf-8") as fh:
        json.dump(state, fh, indent=2, ensure_ascii=False)

def get_broker_offset(state):
    return float(state.get("broker_offset", DEFAULT_BROKER_OFFSET))

def get_cent_balance(state):
    """Ambil saldo Cent terbaru dari state.json (/saldo), fallback ke CENT_BALANCE_USC."""
    try:
        val = float(state.get("cent_balance_usc", CENT_BALANCE_USC))
        return val if val > 0 else CENT_BALANCE_USC
    except (TypeError, ValueError):
        return CENT_BALANCE_USC

def market_open(now):
    t = now.astimezone(NY)
    if t.weekday() == 5 or (t.weekday() == 4 and t.hour >= 17):
        return False
    if t.weekday() == 6 and t.hour < 18:
        return False
    return t.hour != 17

def rollover_blocked(now):
    """Blokir pembukaan sinyal baru pada jam Rollover Spread Exness (04:00 - 06:00 WIB)."""
    wib = now.astimezone(WIB)
    if 4 <= wib.hour < 6:
        return True, f"Jam Rollover Spread Exness ({wib:%H:%M} WIB, blokir 04:00-06:00 WIB)"
    return False, ""

def poll_interval():
    keys = max(len(TWELVEDATA_KEYS), 1)
    return max(30.0, 82800 * 1.4 / (0.85 * 800 * keys))

def trading_window_wib(now):
    wib = now.astimezone(WIB)
    if wib.weekday() in (5, 6):
        return None, None
    hm = wib.hour * 60 + wib.minute
    if 8 * 60 + 30 <= hm <= 9 * 60 + 30:
        return "PAGI", "🌅 𝗦𝗘𝗦𝗜 𝗣𝗔𝗚𝗜 (𝗔𝗦𝗜𝗔)"
    if 14 * 60 + 20 <= hm <= 15 * 60 + 25:
        return "SIANG", "☀️ 𝗦𝗘𝗦𝗜 𝗘𝗥𝗢𝗣𝗔"
    if 20 * 60 + 30 <= hm <= 23 * 60 + 30:
        return "MALAM", "🌙 𝗦𝗘𝗦𝗜 𝗡𝗘𝗪 𝗬𝗢𝗥𝗞"
    return None, None

def calc_cent_lot(risk_usd, balance_usc=CENT_BALANCE_USC):
    """
    Hitung lot aman akun Exness Cent XAUUSDc (1 lot = 1 oz, gerak $1 = 100 USC).
    Risiko 1% - 2% dari saldo USC. Dibulatkan ke bawah.
    """
    risk_usc_min = balance_usc * RISK_PCT_MIN
    risk_usc_max = balance_usc * RISK_PCT_MAX
    if risk_usd <= 0:
        return 0.01, 0.01
    lot_min = max(0.01, math.floor(risk_usc_min / (risk_usd * 100.0) * 100 + 1e-9) / 100)
    lot_max = max(lot_min, math.floor(risk_usc_max / (risk_usd * 100.0) * 100 + 1e-9) / 100)
    return lot_min, lot_max

def sig_outcome(sig):
    """Hasil akhir sinyal untuk statistik: TP / SL / BEP / None (belum selesai)."""
    us = sig.get("user_status")
    ar = sig.get("auto_result", "OPEN")
    if us == "TP":
        return "TP"
    if us == "SL":
        return "SL"
    if us in ("VALID_SKIP", "INVALID"):
        return None
    if ar in ("TP2", "TP1_BEP", "TP1"):
        return "TP"
    if ar == "BEP":
        return "BEP"
    if ar == "SL":
        return "SL"
    return None

# ============================ DATA & SINKRONISASI ============================
def make_frame(rows):
    df = pd.DataFrame(rows, columns=["ts", "Open", "High", "Low", "Close", "Volume"])
    df = df.dropna(subset=["ts", "Open", "High", "Low", "Close"])
    df["Volume"] = df["Volume"].fillna(0.0)
    df.index = pd.to_datetime(df.pop("ts"), unit="s", utc=True)
    df = df[~df.index.duplicated()].sort_index()
    mask_open = np.array([market_open(t.to_pydatetime()) for t in df.index], dtype=bool)
    return df.loc[mask_open]

def filter_wick_spikes(df, mult=3.5):
    """Wick Spike Filter khusus analisis struktur (harga asli tetap dipakai untuk SL & tracking)."""
    if len(df) < 20:
        return df
    out = df.copy()
    prev = out["Close"].shift(1)
    tr = pd.concat([out["High"] - out["Low"], (out["High"] - prev).abs(),
                    (out["Low"] - prev).abs()], axis=1).max(axis=1)
    med_tr = tr.rolling(20, min_periods=5).median().bfill()
    cap = med_tr * mult
    body_top = out[["Open", "Close"]].max(axis=1)
    body_bot = out[["Open", "Close"]].min(axis=1)
    out["High"] = np.minimum(out["High"], body_top + cap)
    out["Low"] = np.maximum(out["Low"], body_bot - cap)
    return out

def fetch_candles(interval, total):
    global KEYPOS
    if not TWELVEDATA_KEYS:
        raise RuntimeError("API key Twelve Data belum diisi (secret TWELVEDATA_API_KEY)")
    name = {"5m": "5min", "30m": "30min", "1h": "1h"}[interval]
    error = "tidak diketahui"
    count = len(TWELVEDATA_KEYS)
    for step in range(count):
        idx = (KEYPOS + step) % count
        try:
            res = requests.get(
                "https://api.twelvedata.com/time_series",
                timeout=30,
                params={
                    "symbol": "XAU/USD",
                    "interval": name,
                    "outputsize": total,
                    "timezone": "UTC",
                    "apikey": TWELVEDATA_KEYS[idx],
                },
            )
            body = res.json()
            if body.get("status") != "ok":
                error = f"{body.get('code', res.status_code)} {body.get('message', '')}"[:200]
                continue
            rows = [
                [datetime.fromisoformat(v["datetime"]).replace(tzinfo=timezone.utc).timestamp()]
                + [num(v[k]) for k in ("open", "high", "low", "close")]
                + [num(v.get("volume"), 0.0)]
                for v in body["values"]
            ]
            KEYPOS = (idx + 1) % count
            return make_frame(rows)
        except Exception as exc:
            error = mask(exc)
    raise RuntimeError(f"Harga XAU/USD gagal diambil: {error}")

def latest_spot_raw():
    if not TWELVEDATA_KEYS:
        raise RuntimeError("API key Twelve Data belum diisi")
    error = "tidak diketahui"
    count = len(TWELVEDATA_KEYS)
    for step in range(count):
        idx = (KEYPOS + step) % count
        try:
            res = requests.get(
                "https://api.twelvedata.com/time_series",
                timeout=30,
                params={
                    "symbol": "XAU/USD",
                    "interval": "5min",
                    "outputsize": 2,
                    "timezone": "UTC",
                    "apikey": TWELVEDATA_KEYS[idx],
                },
            )
            body = res.json()
            if body.get("status") != "ok":
                error = f"{body.get('code', res.status_code)} {body.get('message', '')}"[:200]
                continue
            newest = body["values"][0]
            price = num(newest["close"])
            if not np.isfinite(price):
                error = "harga Close tidak valid"
                continue
            ts = datetime.fromisoformat(newest["datetime"]).replace(tzinfo=timezone.utc)
            age = (datetime.now(timezone.utc) - ts).total_seconds() / 60
            return float(price), float(age)
        except Exception as exc:
            error = mask(exc)
    raise RuntimeError(f"Harga Twelve Data gagal diambil: {error}")

def get_reference():
    if REF["val"] and time.time() - REF["ts"] < 240:
        return REF["val"]
    try:
        res = requests.get("https://api.gold-api.com/price/XAU", timeout=15)
        res.raise_for_status()
        price = num(res.json()["price"])
        if price > 500:
            REF.update(ts=time.time(), val=price)
            return price
    except Exception:
        pass
    return REF["val"] if time.time() - REF["ts"] < 900 else None

def resample(df, rule, offset=None):
    agg = {"Open": "first", "High": "max", "Low": "min", "Close": "last"}
    if "Volume" in df.columns:
        agg["Volume"] = "sum"
    kwargs = {"offset": offset} if offset else {}
    out = df.resample(rule, **kwargs).agg(agg)
    return out.dropna(subset=PRICE_COLS)

def get_frames():
    now = time.time()
    out = {}
    for tf, (total, every) in TF_PLAN.items():
        if tf not in FRAMES:
            FRAMES[tf], FRAME_TS[tf] = fetch_candles(tf, total), now
        elif now - FRAME_TS[tf] >= every:
            tail, old = fetch_candles(tf, 12), FRAMES[tf]
            FRAMES[tf] = pd.concat([old[~old.index.isin(tail.index)], tail]).sort_index().tail(total + 300)
            FRAME_TS[tf] = now
        out[tf] = FRAMES[tf].copy()
    return out

def load_market(now, broker_offset=0.0):
    raw = get_frames()
    if min(len(v) for v in raw.values()) < 250:
        raise RuntimeError("Data candle kurang")
    age = (now - raw["5m"].index[-1].to_pydatetime()).total_seconds() / 60
    if market_open(now) and age > MAX_AGE_MIN:
        raise RuntimeError(f"Data basi {age:.0f} menit")
    price_raw = float(raw["5m"]["Close"].iloc[-1])
    reference = get_reference()
    ref_ok = bool(reference) and market_open(now)
    if ref_ok and abs(price_raw - reference) > MAX_DIFF_USD:
        log("WARN", f"Selisih harga: Twelve Data {price_raw:.2f} vs pembanding {reference:.2f} "
                    f"(> ${MAX_DIFF_USD:.1f}), analisis tetap dilanjutkan")
        ref_ok = False
    data = {}
    for tf, df in raw.items():
        adj = df.copy()
        adj[PRICE_COLS] = adj[PRICE_COLS] + broker_offset
        df_adj = filter_wick_spikes(adj)
        closed = df_adj.index + pd.Timedelta(minutes=MINUTES[tf]) <= pd.Timestamp(now)
        data[tf] = df_adj[closed]
        if tf == "5m":
            data["live"] = df_adj[~closed]
            data["5m_raw"] = adj[closed]
            data["live_raw"] = adj[~closed]
    data["price"] = price_raw + broker_offset
    data["price_raw"] = price_raw
    data["offset"] = broker_offset
    data["asof"] = now
    data["verified"] = ref_ok
    return data

def daily_bars(h1):
    shifted = h1.copy()
    shifted.index = h1.index.tz_convert(NY).tz_localize(None) + pd.Timedelta(hours=7)
    return resample(shifted, "1D")

# ============================ ANALISIS 4 METODE + v8.2 ==============================
def atr(df, period=14):
    prev = df["Close"].shift(1)
    tr = pd.concat([df["High"] - df["Low"], (df["High"] - prev).abs(),
                    (df["Low"] - prev).abs()], axis=1).max(axis=1)
    value = num(tr.tail(period).mean(), 0.0)
    return value if value > 0 else 1.0

def is_quiet_market(m5, h4):
    return atr(m5) < 0.45 or atr(h4) < 3.0

def volume_profile_poc(df, bins=24):
    if len(df) < 30:
        return None
    part = df.tail(120)
    i_low = int(part["Low"].to_numpy().argmin())
    i_high = int(part["High"].to_numpy().argmax())
    start_i, end_i = sorted((i_low, i_high))
    seg = part.iloc[start_i:end_i + 1] if end_i - start_i >= 5 else part

    p_min, p_max = float(seg["Low"].min()), float(seg["High"].max())
    if p_max - p_min <= 0.1:
        return None

    weights = np.clip(np.nan_to_num(seg["Volume"].to_numpy(dtype=float), nan=0.0), 0.0, None) if "Volume" in seg.columns else np.zeros(len(seg))
    if weights.sum() <= 0:
        weights = np.ones(len(seg))

    edges = np.linspace(p_min, p_max, bins + 1)
    hist = np.zeros(bins, dtype=float)
    lows, highs = seg["Low"].to_numpy(), seg["High"].to_numpy()
    for lo, hi, w in zip(lows, highs, weights):
        if w <= 0:
            continue
        if hi <= lo:
            idx = min(bins - 1, max(0, int((lo - p_min) / (p_max - p_min) * bins)))
            hist[idx] += w
        else:
            b0 = max(0, int((lo - p_min) / (p_max - p_min) * bins))
            b1 = min(bins - 1, int((hi - p_min) / (p_max - p_min) * bins))
            share = w / max(1, (b1 - b0 + 1))
            for b in range(b0, b1 + 1):
                hist[b] += share

    poc_idx = int(np.argmax(hist))
    return float((edges[poc_idx] + edges[poc_idx + 1]) / 2.0)

def zone_premium_discount(df, price, lookback=100):
    part = df.tail(lookback)
    lo, hi = float(part["Low"].min()), float(part["High"].max())
    if hi <= lo:
        return "EQUILIBRIUM", (lo + hi) / 2.0
    mid = (lo + hi) / 2.0
    if price < mid:
        return "DISCOUNT", mid
    if price > mid:
        return "PREMIUM", mid
    return "EQUILIBRIUM", mid

def sacred_lines(df, tf, max_lines=6):
    a = atr(df)
    body = df[["Open", "Close"]].to_numpy()
    prices = np.concatenate([body.max(axis=1), body.min(axis=1)])
    ids = np.concatenate([np.arange(len(df))] * 2)
    order = np.argsort(prices)
    prices, ids = prices[order], ids[order]
    ends = np.searchsorted(prices, prices + 0.3 * a, side="right")
    cand = sorted(((int(j - i), i, j) for i, j in enumerate(ends) if j - i >= 3), reverse=True)
    chosen = []
    for _, i, j in cand:
        price = float(np.median(prices[i:j]))
        if all(abs(price - c["price"]) > 1.2 * a for c in chosen):
            chosen.append({"price": price, "touches": len(set(ids[i:j])), "tf": tf})
        if len(chosen) >= max_lines:
            break
    best = max((c["touches"] for c in chosen), default=1)
    for c in chosen:
        r = c["touches"] / best
        c["power"] = "KUAT" if r >= 0.75 else "SEDANG" if r >= 0.5 else "LEMAH"
    return chosen

def snd_zones(df, tf):
    a = atr(df)
    o, h, lw, c = (df[k].to_numpy() for k in ("Open", "High", "Low", "Close"))
    zones = []
    for i in range(20, len(df) - 2):
        move = c[i + 1] - o[i + 1]
        if abs(c[i] - o[i]) > 0.7 * a or abs(move) < 1.2 * a:
            continue
        lo, hi = float(lw[i]), float(h[i])
        if move > 0:
            if (c[i + 2:] < lo).any():
                continue
            kind, side = "DEMAND", "BUY"
            bos = c[i + 1:i + 4].max() > h[i - 20:i].max()
            touched = (lw[i + 3:] <= hi).any()
        else:
            if (c[i + 2:] > hi).any():
                continue
            kind, side = "SUPPLY", "SELL"
            bos = c[i + 1:i + 4].min() < lw[i - 20:i].min()
            touched = (h[i + 3:] >= lo).any()
        status = ("SUDAH DITES" if touched else "FRESH") + (" + BOS" if bos else "")
        zones.append({
            "kind": kind, "side": side, "lo": lo, "hi": hi, "tf": tf,
            "status": status, "fresh": not touched, "bos": bool(bos), "start": i
        })
    price = float(c[-1])
    out = []
    for kind in ("DEMAND", "SUPPLY"):
        pool = [z for z in zones if z["kind"] == kind and (z["fresh"] or z["bos"])]
        pool.sort(key=lambda z: abs((z["lo"] + z["hi"]) / 2 - price))
        out += pool[:3]
    return out

def swings(df, k=3):
    h, lw = df["High"].to_numpy(), df["Low"].to_numpy()
    highs = [i for i in range(k, len(df) - k) if h[i] == h[i - k:i + k + 1].max()]
    lows = [i for i in range(k, len(df) - k) if lw[i] == lw[i - k:i + k + 1].min()]
    return highs, lows

def channel(df, length=80):
    part = df.tail(length)
    x = np.arange(len(part))
    slope, icpt = np.polyfit(x, part["Close"].to_numpy(), 1)
    base = slope * x + icpt
    upper = base + (part["High"].to_numpy() - base).max()
    lower = base + (part["Low"].to_numpy() - base).min()
    drift = slope * len(part) / atr(df)
    trend = "NAIK" if drift > 2 else "TURUN" if drift < -2 else "DATAR"
    return {"upper": upper, "lower": lower, "mid": (upper + lower) / 2, "trend": trend, "start_idx": len(df) - len(part)}

FIB_RATIOS = (0.618, 0.786, 0.886)

def rsi_series(close, period=14):
    delta = close.diff()
    gain = delta.clip(lower=0).ewm(alpha=1 / period, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1 / period, adjust=False).mean()
    out = 100 - 100 / (1 + gain / loss.replace(0, np.nan))
    out = out.where(loss > 0, 100.0)
    out = out.where((loss > 0) | (gain > 0), 50.0)
    return out.fillna(50.0)

def _merge_ties(idx, k):
    out = []
    for i in idx:
        if out and i - out[-1] <= k:
            out[-1] = i
        else:
            out.append(i)
    return out

def divergence(df, k=3, lookback=70, fresh=15):
    n = len(df)
    if n < 40:
        return None
    r = rsi_series(df["Close"]).to_numpy()
    h, lw = df["High"].to_numpy(), df["Low"].to_numpy()
    base = max(n - lookback, k)
    highs = _merge_ties([i for i in range(base, n - k) if h[i] == h[i - k:i + k + 1].max()], k)
    lows = _merge_ties([i for i in range(base, n - k) if lw[i] == lw[i - k:i + k + 1].min()], k)
    found = []
    if len(highs) >= 2:
        i, j = highs[-2], highs[-1]
        if j - i >= 5 and n - 1 - j <= fresh and h[j] > h[i] and r[j] < r[i] - 2 and r[i] >= 55:
            found.append({"type": "BEARISH", "ago": n - 1 - j})
    if len(lows) >= 2:
        i, j = lows[-2], lows[-1]
        if j - i >= 5 and n - 1 - j <= fresh and lw[j] < lw[i] and r[j] > r[i] + 2 and r[i] <= 45:
            found.append({"type": "BULLISH", "ago": n - 1 - j})
    return min(found, key=lambda d: d["ago"]) if found else None

def overextended(df):
    close = df["Close"]
    rsi_now = float(rsi_series(close).iloc[-1])
    stretch = (float(close.iloc[-1]) - float(close.ewm(span=20, adjust=False).mean().iloc[-1])) / atr(df)
    if rsi_now >= 70 or stretch >= 3:
        return "NAIK"
    if rsi_now <= 30 or stretch <= -3:
        return "TURUN"
    return None

def fib_levels(top, bottom, up):
    span = top - bottom
    if span <= 0:
        return []
    if up:
        return [{"r": r, "price": top - r * span, "side": "BUY"} for r in FIB_RATIOS]
    return [{"r": r, "price": bottom + r * span, "side": "SELL"} for r in FIB_RATIOS]

def fib_hit(side, lo, hi, studies):
    best = None
    for st in studies:
        for f in st["fibs"]:
            if f["side"] == side and lo - MERGE * 0.5 <= f["price"] <= hi + MERGE * 0.5:
                if best is None or (best[0] >= 0.9 and f["r"] < 0.9):
                    best = (f["r"], st["tf"])
    return best

def study(df, tf):
    highs, lows = swings(df)
    h, lw, n = df["High"].to_numpy(), df["Low"].to_numpy(), len(df)

    def trendline(idx, series):
        if len(idx) < 2:
            return None
        i, j = idx[-2], idx[-1]
        slope = (series[j] - series[i]) / (j - i)
        return {"i": i, "j": j, "yi": float(series[i]), "yj": float(series[j]),
                "slope": float(slope), "now": float(series[j] + slope * (n - j))}

    trend = "DATAR"
    if len(highs) >= 2 and len(lows) >= 2:
        up_h, up_l = h[highs[-1]] > h[highs[-2]], lw[lows[-1]] > lw[lows[-2]]
        if up_h and up_l:
            trend = "NAIK"
        elif not up_h and not up_l:
            trend = "TURUN"
    if trend == "DATAR":
        mean = float(df["Close"].tail(50).mean())
        gap = float(df["Close"].iloc[-1]) - mean
        trend = "NAIK" if gap > atr(df) else "TURUN" if gap < -atr(df) else "DATAR"
    if trend == "DATAR" and len(df) > 100:
        net = float(df["Close"].iloc[-1] - df["Close"].iloc[-100])
        trend = "NAIK" if net > 4 * atr(df) else "TURUN" if net < -4 * atr(df) else "DATAR"
    part = df.tail(100)
    top, bottom = float(part["High"].max()), float(part["Low"].min())
    up = int(part["Low"].to_numpy().argmin()) < int(part["High"].to_numpy().argmax())
    poc = volume_profile_poc(df)
    return {
        "df": df, "channel": channel(df), "tf": tf, "a": atr(df), "trend": trend,
        "lines": sacred_lines(df, tf), "zones": snd_zones(df, tf),
        "res_line": trendline(highs, h), "sup_line": trendline(lows, lw),
        "swing_high": [float(h[i]) for i in highs[-6:]], "swing_low": [float(lw[i]) for i in lows[-6:]],
        "fibo": (bottom + 1.618 * (top - bottom)) if up else (top - 1.618 * (top - bottom)),
        "fibo_dir": "NAIK" if up else "TURUN",
        "fibs": fib_levels(top, bottom, up), "rsi": float(rsi_series(df["Close"]).iloc[-1]),
        "div": divergence(df), "over": overextended(df), "poc": poc
    }

def compute_m30_bounds(m30_st, price):
    """
    Hitung 3 Garis Batas M30 (v8.2):
    - UPPER / RESISTANCE (ATAP): resistance / supply / garis sakti M30 terkuat di atas harga
    - LOWER / SUPPORT (LANTAI): support / demand / garis sakti M30 terkuat di bawah harga
    - MIDDLE (TENGAH / TP1): titik tengah (UPPER + LOWER) / 2
    """
    res_cand = []
    sup_cand = []
    for z in m30_st["zones"]:
        if z["side"] == "SELL" and z["lo"] > price - 1.0:
            res_cand.append((z["lo"], "KUAT" if (z["fresh"] or z["bos"]) else "RAWAN JEBOL"))
        if z["side"] == "BUY" and z["hi"] < price + 1.0:
            sup_cand.append((z["hi"], "KUAT" if (z["fresh"] or z["bos"]) else "RAWAN JEBOL"))
    for l in m30_st["lines"]:
        pwr = "KUAT" if l["power"] == "KUAT" else "RAWAN JEBOL"
        if l["price"] > price:
            res_cand.append((l["price"], pwr))
        elif l["price"] < price:
            sup_cand.append((l["price"], pwr))
    for p in m30_st["swing_high"]:
        if p > price:
            res_cand.append((p, "RAWAN JEBOL"))
    for p in m30_st["swing_low"]:
        if p < price:
            sup_cand.append((p, "RAWAN JEBOL"))

    df30 = m30_st["df"].tail(90)
    upper, u_status = (min(res_cand, key=lambda x: abs(x[0] - price))) if res_cand else (float(df30["High"].max()), "RAWAN JEBOL")
    lower, l_status = (min(sup_cand, key=lambda x: abs(x[0] - price))) if sup_cand else (float(df30["Low"].min()), "RAWAN JEBOL")
    if upper <= lower:
        upper = max(price + 5.0, float(df30["High"].max()))
        lower = min(price - 5.0, float(df30["Low"].min()))
    middle = (upper + lower) / 2.0
    return {
        "upper": float(upper), "upper_status": u_status,
        "lower": float(lower), "lower_status": l_status,
        "middle": float(middle),
        "span": float(upper - lower),
    }

def detect_wm_pattern(m5_raw, lookback=25):
    """
    Deteksi matematis Pola W (Double Bottom / Higher Low + Bullish Close) dan
    Pola M (Double Top / Lower High + Bearish Close) pada 15-25 candle M5 terakhir.
    Mengembalikan dict {"type": "W"|"M", "points": [(idx_rel, price), ...], "neckline": float} atau None.
    """
    if m5_raw is None or len(m5_raw) < 16:
        return None
    part = m5_raw.tail(lookback)
    n = len(part)
    o = part["Open"].to_numpy()
    h = part["High"].to_numpy()
    lw = part["Low"].to_numpy()
    c = part["Close"].to_numpy()
    tol = max(1.0, atr(part) * 1.2)

    last_idx = n - 1
    last_bull = c[last_idx] > o[last_idx]
    last_bear = c[last_idx] < o[last_idx]
    last_rng = max(h[last_idx] - lw[last_idx], 0.01)

    # Cari Pola W (BUY): 2 lembah bawah dengan lembah ke-2 di paruh akhir + candle hijau close
    low_pivots = [i for i in range(2, n - 2) if lw[i] == lw[i - 2:i + 3].min()]
    if last_bull and len(low_pivots) >= 2:
        l1, l2 = low_pivots[-2], low_pivots[-1]
        if 3 <= (l2 - l1) <= 18 and l2 >= n - 8:
            wick_rej = (min(o[l2], c[l2]) - lw[l2]) >= 0.25 * max(h[l2] - lw[l2], 0.01) or (min(o[last_idx], c[last_idx]) - lw[last_idx]) >= 0.25 * last_rng
            higher_or_eq = lw[l2] >= lw[l1] - tol * 0.5 and abs(lw[l2] - lw[l1]) <= tol * 1.8
            if higher_or_eq and wick_rej:
                mid_high_idx = l1 + int(np.argmax(h[l1:l2 + 1]))
                neck = float(h[mid_high_idx])
                if c[last_idx] >= min(neck, (neck + lw[l2]) / 2.0):
                    return {
                        "type": "W",
                        "side": "BUY",
                        "neckline": neck,
                        "points": [
                            (max(0, l1 - 2) - n, float(h[max(0, l1 - 2)])),
                            (l1 - n, float(lw[l1])),
                            (mid_high_idx - n, neck),
                            (l2 - n, float(lw[l2])),
                            (last_idx - n, float(c[last_idx])),
                        ],
                    }

    # Cari Pola M (SELL): 2 puncak atas dengan puncak ke-2 di paruh akhir + candle merah close
    high_pivots = [i for i in range(2, n - 2) if h[i] == h[i - 2:i + 3].max()]
    if last_bear and len(high_pivots) >= 2:
        h1, h2 = high_pivots[-2], high_pivots[-1]
        if 3 <= (h2 - h1) <= 18 and h2 >= n - 8:
            wick_rej = (h[h2] - max(o[h2], c[h2])) >= 0.25 * max(h[h2] - lw[h2], 0.01) or (h[last_idx] - max(o[last_idx], c[last_idx])) >= 0.25 * last_rng
            lower_or_eq = h[h2] <= h[h1] + tol * 0.5 and abs(h[h2] - h[h1]) <= tol * 1.8
            if lower_or_eq and wick_rej:
                mid_low_idx = h1 + int(np.argmin(lw[h1:h2 + 1]))
                neck = float(lw[mid_low_idx])
                if c[last_idx] <= max(neck, (neck + h[h2]) / 2.0):
                    return {
                        "type": "M",
                        "side": "SELL",
                        "neckline": neck,
                        "points": [
                            (max(0, h1 - 2) - n, float(lw[max(0, h1 - 2)])),
                            (h1 - n, float(h[h1])),
                            (mid_low_idx - n, neck),
                            (h2 - n, float(h[h2])),
                            (last_idx - n, float(c[last_idx])),
                        ],
                    }
    return None

def build_areas(h4, m30, m5_zones, ref):
    items = []
    poc_m30 = m30.get("poc")
    poc_h4 = h4.get("poc")
    for st in (m30, h4):
        tf = st["tf"]
        for z in st["zones"]:
            score = (2 if z["fresh"] else 1) + z["bos"] + (tf == "H4")
            items.append((z["side"], z["hi"] if z["side"] == "BUY" else z["lo"], score,
                          f"SnD {tf} {z['status']}"))
        for l in st["lines"]:
            if l["power"] != "LEMAH":
                items.append(("BUY" if l["price"] < ref else "SELL", l["price"],
                              2 if l["power"] == "KUAT" else 1, f"Garis Sakti {tf} {l['power']}"))
    for key, side, label in (("sup_line", "BUY", "Garis Tren M30"), ("res_line", "SELL", "Garis Tren M30")):
        if m30[key]:
            items.append((side, m30[key]["now"], 1, label))
    items += [("BUY", p, 1, "Support M30") for p in m30["swing_low"] if p < ref]
    items += [("SELL", p, 1, "Resisten M30") for p in m30["swing_high"] if p > ref]

    areas = []
    for side in ("BUY", "SELL"):
        sign = 1 if side == "BUY" else -1
        pool = sorted((x for x in items if x[0] == side), key=lambda x: -sign * x[1])
        groups = []
        for item in pool:
            if groups and abs(groups[-1][0][1] - item[1]) <= MERGE:
                groups[-1].append(item)
            else:
                groups.append([item])
        for group in groups:
            labels = {}
            for _, _, score, label in group:
                labels[label] = max(score, labels.get(label, 0))
            total = sum(labels.values())
            if total < 2:
                continue
            level = group[0][1]
            names = list(labels)

            near_poc = None
            for p_val, p_tf in ((poc_m30, "M30"), (poc_h4, "H4")):
                if p_val is not None and abs(level - p_val) <= 1.5:
                    near_poc = (p_val, p_tf)
                    break

            if near_poc:
                p_val, p_tf = near_poc
                half = ZONE_WIDTH_POC / 2.0
                lo, hi = p_val - half, p_val + half
                near_edge = hi if side == "BUY" else lo
                total += 2
                names.append(f"POC {p_tf} ({p_val:.2f})")
            else:
                near_edge = level + sign * 0.3
                far_edge = near_edge - sign * ZONE_WIDTH
                lo, hi = sorted((near_edge, far_edge))

            fib = fib_hit(side, lo, hi, (m30, h4))
            if fib:
                total += 2 if fib[0] < 0.9 else 1
                names.append(f"Fibo {fib[0]} {fib[1]}")
            if any(z["side"] == side and z["lo"] <= hi and z["hi"] >= lo for z in m5_zones):
                names.append("SnD M5")
                total += 1
            areas.append({
                "side": side, "lo": lo, "hi": hi, "level": near_edge,
                "score": total, "labels": names, "fibo": fib,
                "poc_confluence": near_poc is not None,
                "golden": bool(fib and any(l.startswith("Garis Sakti") for l in labels))
            })
    return areas

def build_dual_map(bounds, areas, price, a5):
    """Peta 2 Sisi Wajib (SISI ATAS = SELL, SISI BAWAH = BUY) selalu tersedia bersamaan."""
    upper, middle, lower = bounds["upper"], bounds["middle"], bounds["lower"]
    risk_est = min(MAX_SL, max(MIN_SL, ZONE_WIDTH + 0.5, 1.2 * a5))

    sup_areas = sorted([a for a in areas if a["side"] == "BUY"], key=lambda a: abs(a["level"] - lower))
    res_areas = sorted([a for a in areas if a["side"] == "SELL"], key=lambda a: abs(a["level"] - upper))
    sell_entry = res_areas[0]["lo"] if res_areas else upper
    buy_entry = sup_areas[0]["hi"] if sup_areas else lower

    sell_plan = {
        "side": "SELL", "entry": sell_entry, "sl": sell_entry + risk_est,
        "tp1": middle, "tp2": lower, "risk": risk_est,
        "cond": "Pola M & candle merah close M5"
    }
    buy_plan = {
        "side": "BUY", "entry": buy_entry, "sl": buy_entry - risk_est,
        "tp1": middle, "tp2": upper, "risk": risk_est,
        "cond": "Pola W & candle hijau close M5"
    }
    near_middle = abs(price - middle) <= max(1.8, 0.22 * bounds["span"])
    return {
        "sell": sell_plan,
        "buy": buy_plan,
        "near_middle": near_middle,
        "status_label": "🛑 WAIT & SEE (DILARANG ENTRY DI TENGAH)" if near_middle else "🎯 PANTAU ZONA ATAS / BAWAH",
        "plan_b_up": {"side": "BUY", "entry": upper + 0.6, "sl": upper - risk_est, "tp": upper + 1.8 * risk_est},
        "plan_b_dn": {"side": "SELL", "entry": lower - 0.6, "sl": lower + risk_est, "tp": lower - 1.8 * risk_est},
    }

def make_setup(area, entry, levels, areas, a5, sl=None):
    side = area["side"]
    sign = 1 if side == "BUY" else -1
    if sl is None:
        risk = min(MAX_SL, max(MIN_SL, ZONE_WIDTH + 0.5, 1.2 * a5))
        sl = entry - sign * risk
    risk = (entry - sl) * sign
    if not 0 < risk <= MAX_SL + 0.01:
        return None
    against = [a["level"] for a in areas if a["side"] != side]
    ahead = sorted({round(t, 2) for t in levels + against if (t - entry) * sign > 0},
                   key=lambda t: abs(t - entry))
    narrow = any(a["side"] != side and a["score"] >= 3 and 0 < (a["level"] - entry) * sign < risk
                 for a in areas)
    first = next((t for t in ahead if 1.2 * risk <= abs(t - entry) <= 2.5 * risk), None)
    tp1 = first if first is not None else entry + sign * 1.5 * risk
    low2 = max(2 * risk, abs(tp1 - entry) + 0.5 * risk)
    second = next((t for t in ahead if low2 <= abs(t - entry) <= 5 * risk), None)
    tp2 = second if second is not None else entry + sign * max(3 * risk, abs(tp1 - entry) + risk)

    bs_side = "SELL" if side == "BUY" else "BUY"
    bs_sign = -sign
    bs_entry = area["lo"] - 0.5 if side == "BUY" else area["hi"] + 0.5
    bs_sl = area["hi"] + 1.0 if side == "BUY" else area["lo"] - 1.0
    bs_risk = max(MIN_SL, abs(bs_entry - bs_sl))
    bs_tp = bs_entry + bs_sign * (1.8 * bs_risk)

    return {
        "side": side, "entry": entry, "sl": sl, "tp1": tp1, "tp2": tp2, "risk": risk, "area": area,
        "tp1_src": "level chart" if first is not None else "proyeksi",
        "tp2_src": "level chart" if second is not None else "proyeksi",
        "narrow": narrow,
        "banting_setir": {"side": bs_side, "entry": bs_entry, "sl": bs_sl, "tp": bs_tp}
    }

def confirm(candle, area):
    o, h, lw, c = (float(candle[k]) for k in ("Open", "High", "Low", "Close"))
    rng = max(h - lw, 0.01)
    if area["side"] == "BUY":
        return lw <= area["hi"] and c > o and c >= area["level"] and (min(o, c) - lw) >= 0.30 * rng
    return h >= area["lo"] and c < o and c <= area["level"] and (h - max(o, c)) >= 0.30 * rng

def levels_of(h4, m30):
    out = []
    for st in (h4, m30):
        out += [l["price"] for l in st["lines"]] + st["swing_high"] + st["swing_low"]
    return out

def entry_setup(area, candle, levels, areas, a5):
    side = area["side"]
    sign = 1 if side == "BUY" else -1
    price = float(candle["Close"])
    tip = float(candle["Low"] if side == "BUY" else candle["High"])
    distal = area["lo"] if side == "BUY" else area["hi"]
    sl = (min(tip, distal) if side == "BUY" else max(tip, distal)) - sign * BUF
    if (price - sl) * sign < MIN_SL:
        sl = price - sign * MIN_SL
    return make_setup(area, price, levels, areas, a5, sl)

def analyze(data):
    m5, price = data["5m"], data["price"]
    h4_df = resample(data["1h"], "4h", offset=H4_RESAMPLE_OFFSET).tail(200)
    m30_df = data["30m"].tail(300)
    m5_df = m5.tail(300)

    st = {"H4": study(h4_df, "H4"), "M30": study(m30_df, "M30"), "M5": study(m5_df, "M5")}
    a5 = atr(m5)
    last = m5.iloc[-1]
    raw5 = data.get("5m_raw")
    last_raw = raw5.loc[last.name] if raw5 is not None and last.name in raw5.index else last
    areas = build_areas(st["H4"], st["M30"], st["M5"]["zones"], float(m5["Close"].iloc[-6]))
    levels = levels_of(st["H4"], st["M30"])
    daily = daily_bars(data["1h"])
    levels += [float(daily.iloc[-2]["High"]), float(daily.iloc[-2]["Low"])]
    h4_trend = st["H4"]["trend"]
    main_trend = h4_trend if h4_trend != "DATAR" else st["M30"]["trend"]

    zone_type_h4, eq_h4 = zone_premium_discount(h4_df, price, 100)
    zone_type_m30, eq_m30 = zone_premium_discount(m30_df, price, 100)
    zone_type = zone_type_h4 if zone_type_h4 != "EQUILIBRIUM" else zone_type_m30

    bounds = compute_m30_bounds(st["M30"], price)
    wm = detect_wm_pattern(raw5 if raw5 is not None else m5)
    dual_map = build_dual_map(bounds, areas, price, a5)

    info = {
        "st": st, "a5": a5, "areas": areas, "levels": levels, "plans": {}, "status": [],
        "daily": daily, "trend": main_trend, "h4_trend": h4_trend, "price": price,
        "asof": data.get("asof"), "zone_type": zone_type, "eq_price": eq_h4,
        "poc_m30": st["M30"]["poc"], "poc_h4": st["H4"]["poc"],
        "quiet": is_quiet_market(m5, h4_df),
        "bounds": bounds, "wm": wm, "dual_map": dual_map,
    }

    for area in sorted(areas, key=lambda a: (abs(a["level"] - price), -a["score"])):
        side = area["side"]
        sign = 1 if side == "BUY" else -1
        distance = (price - area["level"]) * sign
        if abs(distance) > 15 * ZONE_WIDTH:
            continue
        plan = make_setup(area, area["level"], levels, areas, a5)
        if not plan:
            continue
        touched_last = bool(last_raw["Low"] <= area["hi"] and last_raw["High"] >= area["lo"])
        confirmed = touched_last and confirm(last_raw, area)
        info["status"].append({
            "area": area, "key": f"{side}{round(area['level'] / (2 * MERGE))}", "distance": distance,
            "plan": plan, "confirmed": confirmed,
            "entry": entry_setup(area, last_raw, levels, areas, a5) if confirmed else None,
            "candle_ts": float(last.name.timestamp())
        })
        if side not in info["plans"] and 0 <= distance <= MAX_PLAN_DIST:
            info["plans"][side] = plan

    for s in info["status"]:
        side = s["area"]["side"]
        want = "BULLISH" if side == "BUY" else "BEARISH"
        aligned = any((st[tf]["div"] or {}).get("type") == want for tf in ("M5", "M30"))
        wm_bonus = 2 if (wm and wm["side"] == side) else 0
        s["score"] = s["area"]["score"] + (1 if aligned else 0) + wm_bonus
        s["wm_match"] = bool(wm and wm["side"] == side)
    return info

def counter_h4(info, side):
    h4 = info["h4_trend"]
    return (h4 == "NAIK" and side == "SELL") or (h4 == "TURUN" and side == "BUY")

def zone_mismatch(info, side):
    zt = info.get("zone_type", "EQUILIBRIUM")
    if side == "BUY" and zt == "PREMIUM":
        return True
    if side == "SELL" and zt == "DISCOUNT":
        return True
    return False

def has_active_open_signal(state, now):
    cutoff = now.timestamp() - ACTIVE_SIGNAL_WINDOW_SEC
    for sig in state.get("signals_log", {}).values():
        if (sig.get("ts", 0) >= cutoff
                and sig.get("auto_result") in ("OPEN", "TP1_BEP")
                and not sig.get("user_status")
                and not sig.get("track_done")):
            return True
    return False

LOG_LAST = {}

def log_throttled(key, level, msg, every=300):
    t = time.time()
    if t - LOG_LAST.get(key, 0) >= every:
        LOG_LAST[key] = t
        log(level, msg)

REASON_LABEL = {
    "di_luar_sesi": "di luar jendela sesi WIB",
    "rollover": "jam Rollover Spread Exness (04:00-06:00 WIB)",
    "batas_harian": "batas sinyal harian tercapai",
    "batas_sl_harian": "batas rugi harian 2x SL tercapai (stop hingga esok)",
    "dua_sl_beruntun": "cooling-down 2x SL beruntun",
    "berita_merah": "jeda berita merah USD (-30 s/d +30 mnt)",
    "pasar_sepi": "pasar terlalu sepi",
    "sinyal_aktif": "masih ada sinyal aktif (OPEN/TP1_BEP)",
    "tidak_ada_area_dekat": "tidak ada area dalam jarak pantau",
    "h4_lawan": "arah berlawanan dengan tren H4",
    "zona_salah": "zona Diskon/Premium tidak cocok",
    "skor_rendah": "skor konfluensi di bawah MIN_SCORE",
    "cooldown": "cooldown 60 menit area",
    "belum_konfirmasi": "menunggu candle konfirmasi M5",
    "sl_melebihi_batas": "konfirmasi ada tetapi SL melebihi MAX_SL",
    "lawan_terlalu_dekat": "area lawan terlalu dekat dengan entry",
    "candle_sudah_dipakai": "candle konfirmasi sudah dipakai",
}

def count_blocks(state, day_str, reasons):
    if not reasons:
        return
    box = state.setdefault("block_stats", {})
    day = box.setdefault(day_str, {})
    for r in reasons:
        day[r] = day.get(r, 0) + 1
    for old in sorted(box)[:-7]:
        del box[old]

def block_summary(state, day_str, top=6):
    day = (state.get("block_stats") or {}).get(day_str) or {}
    if not day:
        return ""
    items = sorted(day.items(), key=lambda kv: -kv[1])[:top]
    return ", ".join(f"{REASON_LABEL.get(k, k)}: {v}x" for k, v in items)

def decide_strict(info, state, now, why=None, detail=None):
    def note(reason, st=None):
        if why is not None:
            why.append(reason)
        if detail is not None and st is not None:
            detail.append((st, reason))

    if has_active_open_signal(state, now):
        note("sinyal_aktif")
        return []
    boxes = state.setdefault("areas", {})
    out = []
    if not info["status"]:
        note("tidak_ada_area_dekat")
    for st in info["status"]:
        side = st["area"]["side"]
        if counter_h4(info, side):
            note("h4_lawan", st)
            continue
        if zone_mismatch(info, side):
            note("zona_salah", st)
            continue
        if st.get("score", st["area"]["score"]) < MIN_SCORE:
            note("skor_rendah", st)
            continue
        box = boxes.setdefault(st["key"], {"conf": 0})
        if now.timestamp() - float(box.get("last_sent", 0)) < SIGNAL_COOLDOWN_SEC:
            note("cooldown", st)
            continue
        if not st["confirmed"]:
            note("belum_konfirmasi", st)
            continue
        if not st["entry"]:
            note("sl_melebihi_batas", st)
            continue
        if st["entry"]["narrow"]:
            note("lawan_terlalu_dekat", st)
            continue
        if box["conf"] == st["candle_ts"]:
            note("candle_sudah_dipakai", st)
            continue
        box["conf"] = st["candle_ts"]
        setup = st["entry"]
        setup["candle_ts"] = st["candle_ts"]
        setup["final_score"] = st["score"]
        setup["area_key"] = st["key"]
        setup["wm_match"] = st.get("wm_match", False)
        out.append(("KONFIRMASI", setup))
    return sorted(out, key=lambda e: -e[1]["final_score"])

def build_diag(state, now):
    wib = now.astimezone(WIB)
    day_str = wib.strftime("%Y-%m-%d")
    sess_key, _ = trading_window_wib(now)
    head = [
        f"{BOT_NAME}",
        f"🩺 <b>DIAGNOSA & PETA 2 SISI</b> | build <code>{BUILD}</code>",
        "━━━━━━━━━━━━━━━━━━━━",
        f"🕒 {wib:%d/%m %H:%M} WIB | " + (f"sesi aktif: <b>{esc(sess_key, 10)}</b>" if sess_key else "<b>di luar jendela sesi</b>"),
    ]
    if not market_open(now):
        return "\n".join(head + ["⏸ Pasar emas sedang tutup."])
    try:
        data = load_market(now, broker_offset=get_broker_offset(state))
        info = analyze(data)
    except Exception as exc:
        return "\n".join(head + [f"⚠️ Data gagal diambil: {esc(exc, 200)}"])

    why, detail = [], []
    sim = copy.deepcopy(state)
    events = decide_strict(info, sim, now, why, detail)
    b = info["bounds"]
    dm = info["dual_map"]
    wm = info.get("wm")
    wm_txt = f"Pola <b>{wm['type']}</b> ({wm['side']})" if wm else "belum terbentuk"

    lines = head + [
        f"💰 Harga <b>{fmt(info['price'])}</b> (offset {data.get('offset', 0.0):+.2f}) | Saldo: <b>{get_cent_balance(state):.0f} USC</b>",
        f"📈 H4 <b>{info['h4_trend']}</b> | M30 <b>{info['st']['M30']['trend']}</b> | M5 <b>{info['st']['M5']['trend']}</b>",
        f"🧭 Zona H4: <b>{info['zone_type']}</b> | POC M30: {fmt(info['poc_m30']) if info.get('poc_m30') else '-'} | Pola M5: {wm_txt}",
        f"━━━━━━━━━━━━━━━━━━━━",
        f"<b>{dm['status_label']}</b>",
        f"🔺 <b>UPPER (ATAP):</b> <code>{fmt(b['upper'])}</code> ({b['upper_status']})",
        f"➖ <b>MIDDLE (TENGAH / TP1):</b> <code>{fmt(b['middle'])}</code>",
        f"🔻 <b>LOWER (LANTAI):</b> <code>{fmt(b['lower'])}</code> ({b['lower_status']})",
        f"━━━━━━━━━━━━━━━━━━━━",
        f"🔴 <b>SISI ATAS (SELL):</b> Entry ~<code>{fmt(dm['sell']['entry'])}</code> | SL <code>{fmt(dm['sell']['sl'])}</code> | TP1 <code>{fmt(dm['sell']['tp1'])}</code> | TP2 <code>{fmt(dm['sell']['tp2'])}</code>",
        f"🟢 <b>SISI BAWAH (BUY):</b> Entry ~<code>{fmt(dm['buy']['entry'])}</code> | SL <code>{fmt(dm['buy']['sl'])}</code> | TP1 <code>{fmt(dm['buy']['tp1'])}</code> | TP2 <code>{fmt(dm['buy']['tp2'])}</code>",
        f"━━━━━━━━━━━━━━━━━━━━",
        f"🔎 Area dipantau: <b>{len(info['status'])}</b> | lolos filter sekarang: <b>{len(events)}</b>",
    ]
    reason_of = {id(st): r for st, r in detail}
    for st in info["status"][:5]:
        ar = st["area"]
        r = reason_of.get(id(st))
        verdict = "✅ lolos semua filter" if r is None else f"⛔ {REASON_LABEL.get(r, r)}"
        lines.append(f"• {ar['side']} {fmt(ar['level'])} (jarak {st['distance']:.1f}, skor {st.get('score', ar['score'])}) → {verdict}")

    for b_flag, b_msg in (
        rollover_blocked(now),
        daily_sl_limit_blocked(state, day_str),
        consecutive_sl_blocked(state, now),
        news_blocked(cached_news(copy.deepcopy(state), now), now),
    ):
        if b_flag:
            lines.append(f"⛔ {esc(b_msg, 120)}")
    if has_active_open_signal(state, now):
        lines.append("⛔ Ada sinyal aktif (OPEN/TP1_BEP) yang menahan sinyal baru.")
    summary = block_summary(state, day_str)
    if summary:
        lines.append(f"📊 Hari ini: <i>{html.escape(summary)}</i>")
    return "\n".join(lines)

# ============================ GRAFIK ANTI-TABRAKAN ============================
BG, BULL, BEAR = "#000000", "#00f5e0", "#ff1fb4"
RED, TEAL, GOLD = "#ff5a5a", "#2fe6c0", "#ffd000"
ORANGE = "#ff9f1c"
CYAN_CH = "#4cc9f0"
BARS = {"H4": 90, "M30": 90, "M5": 90}
RIGHT_MARGIN = 0.28
LINE_COLOR = {"KUAT": GOLD, "SEDANG": "#ff8c1a", "LEMAH": "#8f8f8f"}

def place(ax, y_target, text, x_anchor, x_text, color, lo, hi, used_ys, min_gap_frac=0.042, fontsize=8.0, ha="left", bg=None):
    span = max(hi - lo, 0.1)
    min_gap = span * min_gap_frac
    y_pos = float(y_target)
    for _ in range(32):
        if all(abs(y_pos - uy) >= min_gap for uy in used_ys):
            break
        if y_pos + min_gap < hi - span * 0.03:
            y_pos += min_gap
        else:
            y_pos -= min_gap
    y_pos = max(lo + span * 0.025, min(hi - span * 0.025, y_pos))
    used_ys.append(y_pos)

    if abs(y_pos - y_target) > span * 0.008:
        ax.plot([x_anchor, x_text - 0.3], [y_target, y_pos], color=color, linewidth=0.7, linestyle=":", alpha=0.8, zorder=6)

    bbox_cfg = {"facecolor": bg, "edgecolor": color, "pad": 1.6, "linewidth": 0.6} if bg else None
    ax.text(x_text, y_pos, text, color="#ffffff" if bg else color, va="center", ha=ha,
            fontsize=fontsize, fontweight="bold", clip_on=False, bbox=bbox_cfg, zorder=7)

def draw_chart(data, info, setup, title, name):
    st = info["st"][name]
    full = st["df"]
    if name == "M5":
        full = pd.concat([full, data["live"].tail(1)])
    df = full.tail(BARS[name])
    n, price = len(df), data["price"]
    right = n / (1 - RIGHT_MARGIN)
    fig, ax = plt.subplots(figsize=(14.5, 8.2))
    fig.patch.set_facecolor(BG)
    ax.set_facecolor(BG)

    lo, hi = float(df["Low"].min()), float(df["High"].max())
    bounds = info.get("bounds")
    if bounds and name in ("M30", "M5"):
        lo = min(lo, bounds["lower"])
        hi = max(hi, bounds["upper"])
    if setup and name != "H4":
        lo = min(lo, setup["sl"], setup["tp1"])
        hi = max(hi, setup["sl"], setup["tp1"])
        if name == "M5":
            lo = min(lo, setup["tp2"], setup["banting_setir"]["tp"])
            hi = max(hi, setup["tp2"], setup["banting_setir"]["tp"])
    pad = (hi - lo) * 0.08
    lo, hi = lo - pad, hi + pad

    # 1. Candles
    for i, (o, h, lw, c) in enumerate(df[["Open", "High", "Low", "Close"]].to_numpy()):
        color = BULL if c >= o else BEAR
        ax.vlines(i, lw, h, color=color, linewidth=1.4, zorder=4)
        ax.add_patch(Rectangle((i - 0.30, min(o, c)), 0.60, max(abs(c - o), (hi - lo) / 900),
                               facecolor=color, edgecolor="none", zorder=3))

    # 2. Channel tren miring
    ch = st.get("channel")
    if ch is not None and len(ch["upper"]) > 1:
        ch_len = len(ch["upper"])
        x_start = max(0, n - ch_len)
        take = n - x_start
        xs = np.arange(x_start, n)
        ax.plot(xs, ch["upper"][-take:], color=CYAN_CH, linewidth=0.9, linestyle="-.", alpha=0.50, zorder=2)
        ax.plot(xs, ch["lower"][-take:], color=CYAN_CH, linewidth=0.9, linestyle="-.", alpha=0.50, zorder=2)

    # 3. Trendline Support / Resistance
    total_len = len(st["df"])
    offset_idx = total_len - min(total_len, BARS[name])
    for key, col in (("res_line", "#ff6b6b"), ("sup_line", "#51cf66")):
        tl = st.get(key)
        if tl:
            x1 = tl["i"] - offset_idx
            x2 = n - 1
            if x2 > x1 and x1 >= -40:
                y2 = tl["yi"] + tl["slope"] * ((total_len - 1) - tl["i"])
                ax.plot([max(0, x1), x2], [tl["yi"] + tl["slope"] * (max(0, x1) - x1), y2],
                        color=col, linewidth=1.0, linestyle=":", alpha=0.70, zorder=2)

    used_ys = []
    x_label = right - (right - n) * 0.94

    # 4. Garis 3 Batas M30 (UPPER / MIDDLE / LOWER)
    if bounds and name in ("M30", "M5"):
        for val, col, lbl in (
            (bounds["upper"], "#ff5a5a", f"UPPER / RESISTANCE (ATAP) {bounds['upper']:.2f}"),
            (bounds["middle"], "#a8dadc", f"MIDDLE (TENGAH / TP1) {bounds['middle']:.2f}"),
            (bounds["lower"], "#2fe6c0", f"LOWER / SUPPORT (LANTAI) {bounds['lower']:.2f}"),
        ):
            if lo < val < hi:
                ax.axhline(val, color=col, linewidth=1.15, linestyle="--", alpha=0.85, zorder=2)
                place(ax, val, lbl, n + 0.4, x_label, col, lo, hi, used_ys, fontsize=7.2)

    # 5. Garis Sakti & Zona SnD
    tfs = {"H4": ("H4",), "M30": ("M30", "H4"), "M5": ("M5", "M30", "H4")}[name]
    for tf in tfs:
        for l in info["st"][tf]["lines"]:
            if (tf == name or l["power"] != "LEMAH") and lo < l["price"] < hi:
                col = LINE_COLOR[l["power"]]
                ax.axhline(l["price"], color=col, linewidth=1.1 if l["power"] == "KUAT" else 0.7,
                           linestyle="--", alpha=0.65, zorder=2)
                if tf == "H4" and l["power"] == "KUAT":
                    place(ax, l["price"], f"GS {tf} {l['price']:.2f}", n + 0.4, x_label, col, lo, hi, used_ys, fontsize=7.0)
        for z in info["st"][tf]["zones"]:
            if z["hi"] > lo and z["lo"] < hi:
                color = TEAL if z["side"] == "BUY" else RED
                y0, y1 = max(z["lo"], lo), min(z["hi"], hi)
                ax.add_patch(Rectangle((n * 0.30, y0), right - n * 0.30, y1 - y0,
                                       facecolor=color, alpha=0.13, edgecolor=color, linewidth=0.8, zorder=1))

    # 6. Garis POC
    poc_val = st.get("poc") or info.get("poc_m30")
    if poc_val is not None and lo < poc_val < hi:
        ax.axhline(poc_val, color=ORANGE, linewidth=1.5, linestyle="--", alpha=0.88, zorder=3)
        place(ax, poc_val, f"POC {poc_val:.2f}", n + 0.5, x_label, ORANGE, lo, hi, used_ys, fontsize=7.8, bg="#3b2600")

    # 7. Pola W / M pada M5 (zig-zag + lingkaran ENTRY putih tipis)
    wm = info.get("wm")
    if name == "M5" and wm and wm.get("points"):
        xs = [n - 1 + pt[0] for pt in wm["points"]]
        ys = [pt[1] for pt in wm["points"]]
        w_col = "#39ff14" if wm["type"] == "W" else "#ff2d55"
        ax.plot(xs, ys, color=w_col, linewidth=1.8, linestyle="-", alpha=0.9, zorder=6)
        ax.scatter([xs[-1]], [ys[-1]], s=170, facecolors="none", edgecolors="#ffffff", linewidths=1.5, zorder=7)
        ax.text(xs[-1], ys[-1], f"  ENTRY ({wm['type']})", color="#ffffff", fontsize=7.8, fontweight="bold", va="bottom", zorder=8)

    # 8. Kotak AREA FINAL ENTRY, SL, TP1, TP2 & Proyeksi Banting Setir
    if setup and name != "H4":
        area = setup["area"]
        ax.add_patch(Rectangle((n - 14, area["lo"]), right - n + 14, area["hi"] - area["lo"],
                               facecolor=GOLD, alpha=0.35, edgecolor="#ffffff", linewidth=1.5, zorder=2))
        ax.text(n - 13.5, area["hi"], " AREA ENTRY ", color="#000000", fontsize=7.5, fontweight="bold",
                va="bottom", bbox={"facecolor": GOLD, "edgecolor": "none", "pad": 1.2}, zorder=6)

        for value, color, lbl in (
            (setup["sl"], "#ff2d55", "SL"),
            (setup["tp1"], "#39ff14", "TP1"),
            (setup["tp2"], "#00e676", "TP2"),
        ):
            if lo < value < hi:
                ax.hlines(value, n - 14, right, color=color, linewidth=1.7, zorder=5)
                place(ax, value, f"{lbl} {value:.2f}", n + 1.0, x_label, color, lo, hi, used_ys, fontsize=8.2, bg="#111111")

        if name == "M5" and setup.get("banting_setir"):
            bs = setup["banting_setir"]
            if lo < bs["tp"] < hi:
                ax.plot([n - 1, n + 10], [bs["entry"], bs["tp"]], color="#ff9f1c", linewidth=1.4, linestyle="--", zorder=5)
                place(ax, bs["tp"], f"PlanB {bs['side']} {bs['tp']:.2f}", n + 10, x_label, "#ff9f1c", lo, hi, used_ys, fontsize=7.8)

    # 9. Harga saat ini
    ax.axhline(price, color="#26a69a", linewidth=1.0, zorder=5)
    place(ax, price, f" NOW {price:.2f} ", n + 0.2, right - 0.5, "#26a69a", lo, hi, used_ys, fontsize=8.3, ha="right", bg="#26a69a")

    sub_status = info["dual_map"]["status_label"] if (name in ("M30", "M5") and not setup) else f"Zona {info.get('zone_type', '-')}"
    ax.set_title(
        f"◆ {title} ({name} | Tren {st['trend']} | {sub_status}) | {datetime.now(WIB):%d/%m %H:%M} WIB ◆",
        color=GOLD, fontsize=11.0, fontweight="bold"
    )
    ax.set_xlim(-1, right)
    ax.set_ylim(lo, hi)
    ax.yaxis.tick_right()
    step = max(1, n // 6)
    ticks = list(range(0, n, step))
    pattern = "%H:%M" if name == "M5" else "%d/%m %H:%M"
    ax.set_xticks(ticks)
    ax.set_xticklabels([df.index[i].tz_convert(WIB).strftime(pattern) for i in ticks], fontsize=8)
    ax.tick_params(colors="#e8e8e8", labelsize=9)
    ax.grid(color="#3a3f4b", linewidth=0.45, linestyle="--", alpha=0.55)
    path = os.path.join(BASE_DIR, f"chart_{name}.png")
    fig.savefig(path, dpi=140, bbox_inches="tight", facecolor=BG)
    plt.close(fig)
    return path

# ============================ TELEGRAM & INTERAKSI ============================
TG_LAST = {"status": None}

def tg_api(method, data=None, photo=None):
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{method}"
    try:
        if photo:
            with open(photo, "rb") as fh:
                res = requests.post(url, data=data, files={"photo": fh}, timeout=60)
        else:
            res = requests.post(url, json=data, timeout=25)
        TG_LAST["status"] = res.status_code
        if res.status_code != 200:
            log("WARN", f"Telegram {method} ditolak HTTP {res.status_code}: {res.text[:200]}")
            return None
        return res.json()
    except Exception as exc:
        TG_LAST["status"] = "exc"
        log("WARN", f"Telegram {method} gagal: {exc}")
        return None

def send_msg(text, reply_markup=None, reply_to=None):
    def build(body, html_mode):
        payload = {"chat_id": TELEGRAM_CHAT_ID, "text": body}
        if html_mode:
            payload["parse_mode"] = "HTML"
        if reply_markup:
            payload["reply_markup"] = reply_markup
        if reply_to:
            payload["reply_to_message_id"] = reply_to
            payload["allow_sending_without_reply"] = True
        return payload

    res = tg_api("sendMessage", build(text, True)) if len(text) <= 4096 else None
    if not (res and res.get("ok")) and (len(text) > 4096 or TG_LAST["status"] == 400):
        plain = html.unescape(re.sub(r"<[^>]+>", "", text))[:4000]
        res = tg_api("sendMessage", build(plain, False))
    return res.get("result", {}).get("message_id") if res and res.get("ok") else None

def is_my_chat(chat_id):
    return str(chat_id) == str(TELEGRAM_CHAT_ID)

STATUS_LABELS = {
    "TP": "✅ KENA TP",
    "SL": "❌ KENA SL",
    "VALID_SKIP": "🎯 CHART VALID (SKIP)",
    "INVALID": "⚠️ SINYAL INVALID / FAKEOUT",
}

def find_sig_by_msg(signals_log, msg_id):
    if not msg_id:
        return None
    for sid, sig in signals_log.items():
        if msg_id in (sig.get("msg_id"), sig.get("prompt_msg_id")):
            return sid
    return None

def handle_kalibrasi(txt, state):
    m = re.match(r"^/kalibrasi(?:@\w+)?\s+(\d+(?:[.,]\d+)?)\s*$", txt, re.IGNORECASE)
    if not m:
        send_msg(
            f"ℹ️ Offset aktif saat ini: <code>{get_broker_offset(state):+.2f}</code> USD\n"
            f"Cara kalibrasi: buka MT5 <b>XAUUSDc</b>, lihat harganya, lalu kirim "
            f"<code>/kalibrasi 2654.30</code>"
        )
        return False
    mt5_price = float(m.group(1).replace(",", "."))
    if not 500 < mt5_price < 20000:
        send_msg("⚠️ Harga MT5 tidak masuk akal. Contoh benar: <code>/kalibrasi 2654.30</code>")
        return False
    try:
        spot, age = latest_spot_raw()
    except Exception as exc:
        send_msg(f"⚠️ Kalibrasi gagal: {esc(exc, 200)}")
        return False
    if age > CALIBRATE_MAX_AGE_MIN:
        send_msg(
            f"⚠️ Kalibrasi dibatalkan: candle Twelve Data terakhir sudah <b>{age:.0f} menit</b> lalu. "
            f"Ulangi saat pasar buka."
        )
        return False
    old = get_broker_offset(state)
    new_off = round(mt5_price - spot, 2)
    state["broker_offset"] = new_off
    warn = "\n⚠️ <i>Selisih cukup besar, pastikan harga dari XAUUSDc di MT5.</i>" if abs(new_off) > 10 else ""
    send_msg(
        f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n"
        f"🎯 <b>Kalibrasi Otomatis Berhasil!</b>\n"
        f"💹 Harga MT5 (XAUUSDc): <code>{mt5_price:.2f}</code>\n"
        f"📡 Close Twelve Data: <code>{spot:.2f}</code> (umur {age:.0f} mnt)\n"
        f"🔧 Offset: <code>{old:+.2f}</code> → <b><code>{new_off:+.2f}</code></b> USD{warn}"
    )
    return True

def handle_saldo(txt, state):
    """Perintah /saldo <angka_usc>: simpan saldo Exness Cent terbaru ke state.json."""
    m = re.match(r"^/saldo(?:@\w+)?\s+(\d+(?:[.,]\d+)?)\s*$", txt, re.IGNORECASE)
    if not m:
        cur = get_cent_balance(state)
        send_msg(
            f"ℹ️ Saldo Cent aktif: <b>{cur:,.0f} USC</b>\n"
            f"Risiko 1%-2%: <b>{cur*RISK_PCT_MIN:.1f} - {cur*RISK_PCT_MAX:.1f} USC</b>\n"
            f"Cara ubah: <code>/saldo 1500</code>"
        )
        return False
    new_bal = float(m.group(1).replace(",", "."))
    if new_bal < 50:
        send_msg("⚠️ Saldo terlalu kecil. Contoh benar: <code>/saldo 1500</code>")
        return False
    old = get_cent_balance(state)
    state["cent_balance_usc"] = round(new_bal, 2)
    send_msg(
        f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n"
        f"💰 <b>Saldo Exness Cent Diperbarui!</b>\n"
        f"📊 Saldo: <code>{old:,.0f}</code> → <b><code>{new_bal:,.0f} USC</code></b>\n"
        f"🛡️ Risiko 1%-2% per trade: <b>{new_bal*RISK_PCT_MIN:.1f} - {new_bal*RISK_PCT_MAX:.1f} USC</b>"
    )
    return True

def process_telegram_feedback(state, now):
    res = tg_api("getUpdates", {"offset": state.get("tg_offset", 0), "timeout": 1})
    if not res or not res.get("ok"):
        return False
    changed = False
    wib = now.astimezone(WIB)
    signals_log = state.setdefault("signals_log", {})

    for upd in res.get("result", []):
        state["tg_offset"] = upd["update_id"] + 1
        changed = True

        if "callback_query" in upd:
            cb = upd["callback_query"]
            cb_id = cb["id"]
            data = cb.get("data", "")
            cb_msg = cb.get("message") or {}
            msg_id = cb_msg.get("message_id")
            chat_id = (cb_msg.get("chat") or {}).get("id")
            if chat_id is not None and not is_my_chat(chat_id):
                continue
            parts = data.split("|")
            if len(parts) == 3 and parts[0] == "xau":
                _, sig_id, status = parts
                sig = signals_log.get(sig_id)
                if not sig:
                    tg_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Sinyal tidak ditemukan."})
                    continue
                if sig.get("user_status"):
                    tg_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": "Sudah tercatat."})
                    continue
                lbl = STATUS_LABELS.get(status, status)
                sig["user_status"] = status
                sig["track_done"] = True
                sig["clicked_at"] = wib.strftime("%Y-%m-%d %H:%M")
                state["awaiting_note_sig"] = sig_id
                tg_api("answerCallbackQuery", {"callback_query_id": cb_id, "text": f"Tercatat: {lbl}"})
                if msg_id:
                    tg_api("editMessageReplyMarkup", {
                        "chat_id": TELEGRAM_CHAT_ID,
                        "message_id": msg_id,
                        "reply_markup": {"inline_keyboard": []},
                    })
                prompt_id = send_msg(
                    f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n"
                    f"🏷 Status sinyal <b>{sig['side']} @ {fmt(sig['entry'])}</b> tercatat: <b>{lbl}</b>\n\n"
                    f"✍️ <i>Reply pesan ini untuk menulis catatan audit manual.</i>",
                    reply_to=msg_id,
                )
                if prompt_id:
                    sig["prompt_msg_id"] = prompt_id

        elif "message" in upd and "text" in upd["message"]:
            msg = upd["message"]
            if not is_my_chat((msg.get("chat") or {}).get("id")):
                continue
            txt = msg["text"].strip()
            low = txt.lower()
            cmd = low.split()[0].split("@")[0] if low.startswith("/") else ""

            if cmd == "/diag":
                send_msg(build_diag(state, now))
            elif cmd == "/rekap":
                send_msg(build_daily_audit(state, wib))
            elif cmd == "/mingguan":
                send_msg(build_weekly_audit(state, wib))
            elif cmd in ("/tes", "/cek"):
                send_status_ping(now, state, is_test=True)
            elif cmd == "/kalibrasi":
                handle_kalibrasi(txt, state)
            elif cmd == "/saldo":
                handle_saldo(txt, state)
            elif cmd == "/offset":
                m = re.match(r"^/offset(?:@\w+)?\s+([+-]?\d+(?:\.\d+)?)$", txt, re.IGNORECASE)
                if m:
                    new_off = float(m.group(1))
                    state["broker_offset"] = new_off
                    send_msg(f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n⚙️ Offset MT5 diperbarui: <code>{new_off:+.2f}</code> USD")
                else:
                    send_msg(f"ℹ️ Offset aktif: <code>{get_broker_offset(state):+.2f}</code> USD | Contoh: <code>/offset 1.5</code>")
            elif not cmd:
                reply = msg.get("reply_to_message") or {}
                sig_id = find_sig_by_msg(signals_log, reply.get("message_id")) or state.get("awaiting_note_sig")
                if sig_id and sig_id in signals_log:
                    signals_log[sig_id]["user_note"] = txt
                    if state.get("awaiting_note_sig") == sig_id:
                        state["awaiting_note_sig"] = None
                    send_msg(
                        f"📝 <b>Catatan Audit Tersimpan!</b>\n"
                        f"<blockquote><i>\"{esc(txt, 450)}\"</i></blockquote>",
                        reply_to=reply.get("message_id"),
                    )
    return changed

# ============================ EVALUASI & AUDIT AI ============================
def ask_gemini_audit(prompt):
    body = {"contents": [{"parts": [{"text": prompt}]}]}
    for model in GEMINI_MODELS:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        for key in GEMINI_KEYS:
            try:
                res = requests.post(url, json=body, headers={"x-goog-api-key": key}, timeout=12)
                if res.status_code == 200:
                    parts = res.json()["candidates"][0]["content"]["parts"]
                    out = "".join(p.get("text", "") for p in parts).strip()
                    if out:
                        return out.replace("*", "")
            except Exception:
                continue
    return "Evaluasi AI sementara tidak tersedia. Silakan tinjau rasio TP/SL dan catatan manual Anda di atas."

def build_daily_audit(state, wib):
    day_str = wib.strftime("%Y-%m-%d")
    logs = [s for s in state.get("signals_log", {}).values() if s.get("date") == day_str]
    total = len(logs)
    outcomes = [sig_outcome(s) for s in logs]
    tp, sl, bep = outcomes.count("TP"), outcomes.count("SL"), outcomes.count("BEP")
    inv = sum(1 for s in logs if s.get("user_status") == "INVALID")
    skip = sum(1 for s in logs if s.get("user_status") == "VALID_SKIP")
    notes = [
        f"- {s['side']} @{fmt(s['entry'])} [{s.get('user_status') or s.get('auto_result', 'OPEN')}]: {str(s['user_note'])[:200]}"
        for s in logs if s.get("user_note")
    ]
    lines = [
        f"{BOT_NAME}",
        f"📊 <b>REKAP & PENILAIAN CHART HARIAN ({day_str})</b>",
        "━━━━━━━━━━━━━━━━━━━━",
        f"• Total Sinyal Terkirim: <b>{total}/{MAX_SIGNALS_PER_DAY}</b>",
        f"• ✅ TP: <b>{tp}</b> | ❌ SL: <b>{sl}/{MAX_DAILY_SL}</b> | ⚖️ BEP: <b>{bep}</b> | 🎯 Skip: <b>{skip}</b> | ⚠️ Invalid: <b>{inv}</b>"
    ]
    blocks = block_summary(state, day_str)
    if blocks:
        lines.append("\n🚧 <b>Alasan Sinyal Tertahan Hari Ini:</b>\n<i>" + html.escape(blocks) + "</i>")
    if notes:
        lines.append("\n📝 <b>Catatan Observasi Anda:</b>\n" + html.escape("\n".join(notes)[:1500]))
    ai_prompt = (
        "Kamu adalah analis kuantitatif XAU/USD yang mengevaluasi akurasi bot scalping v2.2 "
        "(Garis Sakti H4, SnD Fresh+BOS, Volume Profile POC, 3 Batas M30, Pola W/M M5). "
        "Berikan evaluasi dalam 2 paragraf singkat. "
        f"DATA: Total {total}, TP {tp}, SL {sl}, BEP {bep}, Skip {skip}, Invalid {inv}. Catatan: {notes}"
    )
    lines.append("\n🧠 <b>Analisa Akurasi Hari Ini:</b>\n<i>" + esc(ask_gemini_audit(ai_prompt), 950) + "</i>")
    return "\n".join(lines)

def build_weekly_audit(state, wib):
    cutoff = (wib - timedelta(days=7)).strftime("%Y-%m-%d")
    logs = [s for s in state.get("signals_log", {}).values() if s.get("date", "") >= cutoff]
    total = len(logs)
    outcomes = [sig_outcome(s) for s in logs]
    tp, sl, bep = outcomes.count("TP"), outcomes.count("SL"), outcomes.count("BEP")
    inv = sum(1 for s in logs if s.get("user_status") == "INVALID")
    by_sess = {}
    for s, outcome in zip(logs, outcomes):
        sess = s.get("session", "LAINNYA")
        by_sess.setdefault(sess, {"tp": 0, "sl": 0, "bep": 0, "inv": 0})
        if outcome == "TP":
            by_sess[sess]["tp"] += 1
        elif outcome == "SL":
            by_sess[sess]["sl"] += 1
        elif outcome == "BEP":
            by_sess[sess]["bep"] += 1
        if s.get("user_status") == "INVALID":
            by_sess[sess]["inv"] += 1
    lines = [
        f"{BOT_NAME}",
        "🏆 <b>AUDIT KELEMAHAN & AKURASI MINGGUAN (SABTU)</b>",
        "━━━━━━━━━━━━━━━━━━━━",
        f"• Total Sinyal Sepekan: <b>{total}</b> setup",
        f"• ✅ TP: <b>{tp}</b> | ❌ SL: <b>{sl}</b> | ⚖️ BEP: <b>{bep}</b> | ⚠️ Invalid: <b>{inv}</b>",
        "• Rincian Per Sesi: " + ", ".join(
            f"{k} (TP:{v['tp']} SL:{v['sl']} BEP:{v['bep']} Inv:{v['inv']})" for k, v in by_sess.items())
    ]
    ai_prompt = (
        "Berikan kesimpulan audit mingguan singkat untuk bot XAU/USD v2.2 "
        f"(TP:{tp}, SL:{sl}, BEP:{bep}, Invalid:{inv}, per sesi: {by_sess})."
    )
    lines.append("\n🔬 <b>Kesimpulan Audit Mingguan:</b>\n<i>" + esc(ask_gemini_audit(ai_prompt), 1500) + "</i>")
    return "\n".join(lines)

# ============================ NEWS & PAGAR PSIKOLOGI ============================
def get_news():
    try:
        res = requests.get(NEWS_URL, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
        res.raise_for_status()
        out = [
            {"time": datetime.fromisoformat(i["date"]).astimezone(WIB), "title": i.get("title", "-")}
            for i in res.json()
            if i.get("country") == "USD" and i.get("impact") == "High"
        ]
        return sorted(out, key=lambda e: e["time"]), True
    except Exception:
        return [], False

def cached_news(state, now):
    box = state.get("news") or {}

    def parse(items):
        return [{"time": datetime.fromisoformat(t).astimezone(WIB), "title": n} for t, n in items]

    if now.timestamp() - box.get("ts", 0) < 3600:
        return parse(box.get("items", [])), True
    if now.timestamp() - float(state.get("news_try", 0)) >= 300:
        state["news_try"] = now.timestamp()
        events, ok = get_news()
        if ok:
            state["news"] = {"ts": now.timestamp(), "items": [[e["time"].isoformat(), e["title"]] for e in events]}
            return events, True
        log_throttled("newsfail", "WARN", "Feed berita GAGAL diambil. Memakai jadwal terakhir tersimpan.", 900)
    return parse(box.get("items", [])), False

def news_blocked(news, now):
    """Blokir berita merah USD -30 s/d +30 menit."""
    for e in news[0]:
        mins = (e["time"] - now).total_seconds() / 60
        if -30 <= mins <= 30:
            return True, f"Berita merah USD: {e['title']} ({e['time']:%H:%M} WIB)"
    return False, ""

def upcoming_news_text(news, now):
    today = now.astimezone(WIB).date()
    items = [e for e in news[0] if e["time"].date() == today and (e["time"] - now).total_seconds() >= -1800]
    if not items:
        return "Tidak ada news merah USD tersisa hari ini (tetap waspada fakeout)."
    return " | ".join(f"{e['time']:%H:%M} WIB {esc(e['title'], 40)}" for e in items[:3])

def daily_sl_limit_blocked(state, day_str):
    """Batas Rugi Harian Mutlak: stop sinyal baru hingga esok hari jika total SL hari ini >= 2."""
    sl_count = sum(
        1 for sig in state.get("signals_log", {}).values()
        if sig.get("date") == day_str and sig_outcome(sig) == "SL"
    )
    if sl_count >= MAX_DAILY_SL:
        return True, f"Batas rugi harian tercapai ({sl_count}/{MAX_DAILY_SL} SL hari ini). STOP hingga esok!"
    return False, ""

def consecutive_sl_blocked(state, now):
    cutoff_ts = now.timestamp() - 3 * 3600
    recent = []
    for sig in state.get("signals_log", {}).values():
        ts = sig.get("ts", 0)
        if ts >= cutoff_ts:
            res = sig_outcome(sig)
            if res:
                recent.append((ts, res))
    recent.sort(key=lambda x: x[0])
    if len(recent) >= 2 and recent[-1][1] == "SL" and recent[-2][1] == "SL":
        return True, "Terkena 2x SL beruntun dalam 3 jam terakhir (Cooling-down aktif)"
    return False, ""

# ============================ STATUS PING & SINYAL ============================
def send_status_ping(now, state=None, is_test=False):
    wib = now.astimezone(WIB)
    state = state if state is not None else load_state()
    offset = get_broker_offset(state)
    bal = get_cent_balance(state)
    sess_key, sess_label = trading_window_wib(now)
    extra = ""
    try:
        data = load_market(now, broker_offset=offset)
        info = analyze(data)
        price_str = f"<b>{fmt(data['price'])}</b> (Offset MT5: <code>{offset:+.2f}</code>)"
        poc_val = info.get("poc_m30")
        poc_str = f"<code>{fmt(poc_val)}</code>" if poc_val else "-"
        trend_str = f"H4: <b>{info['h4_trend']}</b> | M30: <b>{info['st']['M30']['trend']}</b> | M5: <b>{info['st']['M5']['trend']}</b>"
        b = info["bounds"]
        extra = (
            f"\n{info['dual_map']['status_label']}\n"
            f"🔺 UPPER: <code>{fmt(b['upper'])}</code> | ➖ MID: <code>{fmt(b['middle'])}</code> | 🔻 LOWER: <code>{fmt(b['lower'])}</code>"
        )
        if is_test:
            for tf_name in ("H4", "M30", "M5"):
                path = draw_chart(data, info, None, f"CEK CHART {tf_name}", tf_name)
                tg_api("sendPhoto", {
                    "chat_id": TELEGRAM_CHAT_ID,
                    "caption": f"📊 <b>{tf_name}</b> | Tren: <b>{info['st'][tf_name]['trend']}</b> | {info['dual_map']['status_label']}",
                    "parse_mode": "HTML"
                }, path)
                time.sleep(0.7)
    except Exception as e:
        price_str = f"<i>(Pasar tutup / info: {esc(e, 100)})</i>"
        trend_str = "-"
        poc_str = "-"

    window_info = f"🟢 Sedang aktif di <b>{sess_label}</b>" if sess_key else "⏸ Di luar 3 jendela wajib WIB (Standby)"
    title = "🧪 <b>HASIL TES & KONEKSI BOT</b>" if is_test else "🟢 <b>BOT SNIPER AKTIF MEMANTAU</b>"
    msg = (
        f"{BOT_NAME}\n{title}\n━━━━━━━━━━━━━━━━━━━━\n"
        f"🕒 Waktu: <b>{wib:%d/%m/%Y %H:%M} WIB</b>\n"
        f"💰 Harga XAUUSDc: {price_str}\n"
        f"💵 Saldo Cent: <b>{bal:,.0f} USC</b>\n"
        f"📈 Struktur Tren: {trend_str}\n"
        f"🎯 POC M30: {poc_str} | 🔖 Build: <code>{BUILD}</code>\n"
        f"🧭 Status Jadwal: {window_info}{extra}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"<i>Perintah: /tes • /saldo &lt;usc&gt; • /kalibrasi &lt;mt5&gt; • /offset &lt;angka&gt; • /rekap • /mingguan • /diag</i>"
    )
    return send_msg(msg)

def format_last5_m5(m5_df):
    rows = []
    for ts, row in m5_df.tail(5).iterrows():
        t_wib = ts.tz_convert(WIB).strftime("%H:%M")
        icon = "🟢" if row["Close"] >= row["Open"] else "🔴"
        rows.append(f"{icon} <code>{t_wib}</code> O:{row['Open']:.2f} H:{row['High']:.2f} L:{row['Low']:.2f} C:{row['Close']:.2f}")
    return "\n".join(rows)

def send_signal_card(data, info, setup, sess_key, sess_label, state, now):
    wib = now.astimezone(WIB)
    day_str = wib.strftime("%Y-%m-%d")
    sig_id = f"{wib:%Y%m%d%H%M%S}"
    area = setup["area"]
    dr = setup["risk"]
    d1, d2 = abs(setup["tp1"] - setup["entry"]), abs(setup["tp2"] - setup["entry"])
    bal = get_cent_balance(state)
    lot_min, lot_max = calc_cent_lot(dr, bal)
    risk_usc_min, risk_usc_max = bal * RISK_PCT_MIN, bal * RISK_PCT_MAX
    min_risk_pct = lot_min * dr * 100.0 / bal * 100.0
    lot_warn = (
        f"⚠️ <i>Lot {lot_min:.2f} berisiko {min_risk_pct:.1f}% saldo (> {RISK_PCT_MAX*100:.0f}%). Pertimbangkan skip.</i>\n"
        if min_risk_pct > RISK_PCT_MAX * 100 + 0.01 else ""
    )
    poc_val = info.get("poc_m30") or info.get("poc_h4")
    bs = setup["banting_setir"]
    b = info["bounds"]
    wm = info.get("wm")
    wm_txt = f" | Pola <b>{wm['type']}</b> ✅" if setup.get("wm_match") and wm else ""
    trend_hdr = "🟢🐂 BULLISH" if info["h4_trend"] == "NAIK" else "🔴🐻 BEARISH" if info["h4_trend"] == "TURUN" else "🟡⏳ SIDEWAYS"
    exec_badge = "✅ <b>EKSEKUSI BUY</b>" if setup["side"] == "BUY" else "🔻 <b>EKSEKUSI SELL</b>"

    for tf_name in ("H4", "M30", "M5"):
        try:
            path = draw_chart(data, info, setup, f"SNIPER {setup['side']}", tf_name)
            cap = f"📊 <b>{tf_name}</b> | Tren: <b>{info['st'][tf_name]['trend']}</b> | Harga: <b>{fmt(data['price'])}</b>"
            tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "caption": cap, "parse_mode": "HTML"}, path)
            time.sleep(0.8)
        except Exception as e:
            log("ERROR", f"Gagal gambar {tf_name}: {e}")

    news_info = upcoming_news_text(cached_news(state, now), now)
    m5_ohlc = format_last5_m5(data["5m"])
    msg = (
        f"{BOT_NAME}\n"
        f"{trend_hdr} | {exec_badge} | {sess_label} (<b>{wib:%H:%M} WIB</b>)\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🧱 <b>PETA 2 SISI (3 BATAS M30 & GARIS SAKTI):</b>\n"
        f"• 🔺 <b>UPPER (ATAP):</b> <code>{fmt(b['upper'])}</code> [{b['upper_status']}]\n"
        f"• ➖ <b>MIDDLE (TENGAH / TP1):</b> <code>{fmt(b['middle'])}</code>\n"
        f"• 🔻 <b>LOWER (LANTAI):</b> <code>{fmt(b['lower'])}</code> [{b['lower_status']}]\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>🎯 <b>RENCANA UTAMA ({setup['side']}){wm_txt}:</b>\n"
        f"• Area Entry: <code>{fmt(area['lo'])} - {fmt(area['hi'])}</code>\n"
        f"• Entry Close M5: <code>{fmt(setup['entry'])}</code>\n"
        f"• SL: <code>{fmt(setup['sl'])}</code> (${dr:.2f})\n"
        f"• TP1: <code>{fmt(setup['tp1'])}</code> (+${d1:.2f}, RR 1:{d1/dr:.1f})\n"
        f"• TP2: <code>{fmt(setup['tp2'])}</code> (+${d2:.2f}, RR 1:{d2/dr:.1f})</blockquote>\n"
        f"🔄 <b>Skenario Lawan / Plan B (Retest):</b> <b>{bs['side']}</b> @ <code>{fmt(bs['entry'])}</code> | SL <code>{fmt(bs['sl'])}</code> | TP <code>{fmt(bs['tp'])}</code>\n"
        f"🧭 Kiblat H4: <b>{info['h4_trend']}</b> | Zona: <b>{info['zone_type']}</b> | Skor: <b>{setup.get('final_score', area['score'])}</b> | POC: <code>{fmt(poc_val) if poc_val else '-'}</code>\n"
        f"🔗 Konfluensi: <i>{esc(', '.join(area['labels']), 280)}</i>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"💰 <b>MANAJEMEN MODAL EXNESS CENT (XAUUSDc):</b>\n"
        f"• Saldo Aktif: <b>{bal:,.0f} USC</b> | Risiko 1%-2%: <b>{risk_usc_min:.1f}-{risk_usc_max:.1f} USC</b>\n"
        f"• Lot Presisi: <b>{lot_min:.2f} - {lot_max:.2f} lot</b> (WAJIB 1 LAYER | geser SL ke BEP saat TP1)\n"
        f"{lot_warn}{SYMBOL_WARNING}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🚨 <b>PERINGATAN NEWS USD (WIB) & FAKEOUT:</b>\n<i>{news_info}</i>\n"
        f"🕯 <b>5 Candle M5 Tutup Terakhir:</b>\n{m5_ohlc}"
    )

    kb = {"inline_keyboard": [
        [
            {"text": "✅ Kena TP", "callback_data": f"xau|{sig_id}|TP"},
            {"text": "❌ Kena SL", "callback_data": f"xau|{sig_id}|SL"}
        ],
        [
            {"text": "🎯 Chart Valid (Skip)", "callback_data": f"xau|{sig_id}|VALID_SKIP"},
            {"text": "⚠️ Invalid / Fakeout", "callback_data": f"xau|{sig_id}|INVALID"}
        ]
    ]}

    msg_id = send_msg(msg, kb)
    if msg_id:
        state.setdefault("signals_log", {})[sig_id] = {
            "id": sig_id, "msg_id": msg_id, "ts": now.timestamp(), "date": day_str,
            "time": wib.strftime("%H:%M"), "session": sess_key, "side": setup["side"],
            "entry": setup["entry"], "sl": setup["sl"], "tp1": setup["tp1"], "tp2": setup["tp2"],
            "h4_trend": info["h4_trend"], "zone_type": info["zone_type"],
            "poc_price": round(poc_val, 2) if poc_val else None,
            "score": setup.get("final_score", area["score"]), "labels": area["labels"],
            "user_status": None, "user_note": "", "auto_result": "OPEN"
        }
        key = setup.get("area_key")
        if key:
            state.setdefault("areas", {}).setdefault(key, {"conf": 0})["last_sent"] = now.timestamp()
        for old_k in sorted(state["signals_log"].keys())[:-150]:
            del state["signals_log"][old_k]
        return True
    return False

def next_auto_status(sig, hi, lo):
    cur = sig.get("auto_result", "OPEN")
    if sig["side"] == "BUY":
        sl_hit, tp1_hit, tp2_hit, entry_hit = lo <= sig["sl"], hi >= sig["tp1"], hi >= sig["tp2"], lo <= sig["entry"]
    else:
        sl_hit, tp1_hit, tp2_hit, entry_hit = hi >= sig["sl"], lo <= sig["tp1"], lo <= sig["tp2"], hi >= sig["entry"]
    if cur == "OPEN":
        if sl_hit:
            return "SL"
        if tp2_hit:
            return "TP2"
        if tp1_hit:
            return "TP1_BEP"
    elif cur == "TP1_BEP":
        if entry_hit:
            return "BEP"
        if tp2_hit:
            return "TP2"
    return None

def notify_status_change(sig, new_status):
    head = f"{sig['side']} @ {fmt(sig['entry'])}"
    texts = {
        "TP1_BEP": f"🎯 <b>TP1 TERSENTUH!</b> ({head})\n✅ TP1: <code>{fmt(sig['tp1'])}</code>\n🛡 <b>Geser SL ke Entry (BEP)</b>: <code>{fmt(sig['entry'])}</code>.",
        "TP2": f"🚀 <b>TP2 TERCAPAI!</b> ({head})\nTarget <code>{fmt(sig['tp2'])}</code> tersentuh. Sinyal ditutup.",
        "BEP": f"⚖️ <b>BEP</b> ({head})\nHarga kembali ke Entry <code>{fmt(sig['entry'])}</code> setelah TP1.",
        "SL": f"❌ <b>SL TERSENTUH</b> ({head})\nSL <code>{fmt(sig['sl'])}</code> kena. Patuhi batas harian & cooling-down.",
        "EXPIRED": f"⌛ <b>SINYAL KEDALUWARSA</b> ({head})\nTidak kena SL/TP1 dalam {TRACK_MAX_HOURS} jam.",
        "EXPIRED_TP1": f"⌛ <b>PELACAKAN SELESAI</b> ({head})\nTP1 tercapai, TP2/BEP belum tersentuh dalam {TRACK_MAX_HOURS} jam.",
    }
    if new_status in texts:
        send_msg(f"{BOT_NAME}\n━━━━━━━━━━━━━━━━━━━━\n{texts[new_status]}", reply_to=sig.get("msg_id"))

def auto_check_open_signals(state, data):
    frames = [data.get("5m_raw", data["5m"])]
    live = data.get("live_raw", data.get("live"))
    if live is not None and len(live):
        frames.append(live)
    df = pd.concat(frames)
    df = df[~df.index.duplicated(keep="last")].sort_index()
    if df.empty:
        return False
    asof = pd.Timestamp(data["asof"]) if data.get("asof") is not None else df.index[-1]
    changed = False
    for sig in state.get("signals_log", {}).values():
        if sig.get("track_done") or sig.get("auto_result") not in ("OPEN", "TP1_BEP"):
            continue
        if sig.get("user_status"):
            sig["track_done"] = True
            changed = True
            continue
        sig_ts = pd.Timestamp.fromtimestamp(float(sig["ts"]), tz="UTC")
        deadline = sig_ts + pd.Timedelta(hours=TRACK_MAX_HOURS)
        part = df[(df.index >= sig_ts) & (df.index <= deadline)]
        finished = False
        for _, row in part.iterrows():
            new = next_auto_status(sig, float(row["High"]), float(row["Low"]))
            if not new:
                continue
            sig["auto_result"] = new
            sig["auto_ts"] = row.name.timestamp()
            changed = True
            notify_status_change(sig, new)
            if new in ("TP2", "BEP", "SL"):
                sig["track_done"] = True
                finished = True
                break
        if not finished and asof >= deadline:
            was_tp1 = sig.get("auto_result") == "TP1_BEP"
            if not was_tp1:
                sig["auto_result"] = "EXPIRED"
            sig["track_done"] = True
            changed = True
            notify_status_change(sig, "EXPIRED_TP1" if was_tp1 else "EXPIRED")
    return changed

# ============================ SIKLUS UTAMA ============================
def cycle(state, now):
    wib = now.astimezone(WIB)
    day_str = wib.strftime("%Y-%m-%d")

    changed = process_telegram_feedback(state, now)

    tries = state.setdefault("audit_tries", {})
    for old_key in sorted(tries)[:-10]:
        del tries[old_key]

    if wib.weekday() == 5 and wib.hour >= 9 and state.get("weekly_audit_sent") != day_str and tries.get(f"w{day_str}", 0) < 3:
        tries[f"w{day_str}"] = tries.get(f"w{day_str}", 0) + 1
        changed = True
        if send_msg(build_weekly_audit(state, wib)):
            state["weekly_audit_sent"] = day_str

    if wib.weekday() < 5 and (wib.hour * 60 + wib.minute) >= (23 * 60 + 35) \
            and state.get("daily_audit_sent") != day_str and tries.get(f"d{day_str}", 0) < 3:
        tries[f"d{day_str}"] = tries.get(f"d{day_str}", 0) + 1
        changed = True
        if send_msg(build_daily_audit(state, wib)):
            state["daily_audit_sent"] = day_str

    if not market_open(now):
        if changed:
            save_state(state)
        return

    offset = get_broker_offset(state)
    data = load_market(now, broker_offset=offset)
    auto_check_open_signals(state, data)

    ro_blocked, ro_reason = rollover_blocked(now)
    if ro_blocked:
        count_blocks(state, day_str, ["rollover"])
        log_throttled("rollover", "SKIP", ro_reason, 1800)
        save_state(state)
        return

    sess_key, sess_label = trading_window_wib(now)
    if not sess_key:
        count_blocks(state, day_str, ["di_luar_sesi"])
        log_throttled("sesi", "INFO", f"Di luar jendela sesi WIB ({wib:%H:%M}), analisis sinyal ditahan", 1800)
        save_state(state)
        return

    today_sigs = [s for s in state.get("signals_log", {}).values() if s.get("date") == day_str]
    if len(today_sigs) >= MAX_SIGNALS_PER_DAY:
        count_blocks(state, day_str, ["batas_harian"])
        log_throttled("batas", "SKIP", f"Batas {MAX_SIGNALS_PER_DAY} sinyal harian tercapai", 1800)
        save_state(state)
        return

    dsl_blocked, dsl_reason = daily_sl_limit_blocked(state, day_str)
    if dsl_blocked:
        count_blocks(state, day_str, ["batas_sl_harian"])
        log_throttled("sl_day", "SKIP", dsl_reason, 1800)
        save_state(state)
        return

    sl_blocked, sl_reason = consecutive_sl_blocked(state, now)
    if sl_blocked:
        count_blocks(state, day_str, ["dua_sl_beruntun"])
        log_throttled("sl2", "SKIP", sl_reason, 600)
        save_state(state)
        return

    news = cached_news(state, now)
    blocked, reason = news_blocked(news, now)
    if blocked:
        count_blocks(state, day_str, ["berita_merah"])
        log_throttled("berita", "SKIP", f"Ditahan karena {reason}", 600)
        save_state(state)
        return

    info = analyze(data)
    price = info["price"]
    if info.get("quiet"):
        count_blocks(state, day_str, ["pasar_sepi"])
        log_throttled("sepi", "SKIP", f"Pasar terlalu sepi (ATR M5 {info['a5']:.2f})", 600)
        save_state(state)
        return

    why = []
    events = decide_strict(info, state, now, why)
    count_blocks(state, day_str, why)
    if not events:
        tally = {}
        for r in why:
            tally[r] = tally.get(r, 0) + 1
        alasan = ", ".join(f"{REASON_LABEL.get(k, k)}={v}" for k, v in sorted(tally.items(), key=lambda kv: -kv[1])) or "-"
        log_throttled("diag", "DIAG", f"harga {price:.2f} | H4 {info['h4_trend']} | ditahan: {alasan}", 300)
    for _, setup in events[:1]:
        send_signal_card(data, info, setup, sess_key, sess_label, state, now)

    save_state(state)

def run_loop():
    end = time.time() + LOOP_MIN * 60
    flag = os.path.join(os.path.dirname(STATE_FILE), "continue")
    try:
        os.remove(flag)
    except OSError:
        pass
    state = load_state()
    start = datetime.now(timezone.utc)
    log("INFO", f"{BOT_NAME} aktif memantau 3 sesi wajib trading (H4 offset {H4_RESAMPLE_OFFSET})...")
    if start.timestamp() - state.get("alive_ping", 0) > 1800:
        if send_status_ping(start, state, is_test=False):
            state["alive_ping"] = start.timestamp()
            save_state(state)

    while time.time() < end - 30:
        began, now = time.time(), datetime.now(timezone.utc)
        try:
            cycle(state, now)
        except Exception as err:
            log("ERROR", f"Cycle error: {err}")
            traceback.print_exc()
            try:
                save_state(state)
            except Exception:
                pass
        time.sleep(max(5.0, poll_interval() - (time.time() - began)))
    try:
        save_state(state)
    except Exception:
        pass
    os.makedirs(os.path.dirname(flag), exist_ok=True)
    with open(flag, "w", encoding="utf-8") as fh:
        fh.write("lanjut")
    return 0

def main():
    mode = os.getenv("BOT_MODE", "")
    now = datetime.now(timezone.utc)
    state = load_state()
    if mode in ("cek", "tes") or "--cek" in sys.argv or "--once" in sys.argv:
        send_status_ping(now, state, is_test=True)
        return 0
    return run_loop()

if __name__ == "__main__":
    sys.exit(main())
