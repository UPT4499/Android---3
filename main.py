import os

BUILD_NO = 92   # bump by 1 with every build; shown at the bottom of App settings
import re
import json
import time
import socket
import struct
import base64
import hashlib
import threading
import queue
import ipaddress
from datetime import datetime, timezone
from urllib.parse import urlparse, quote, unquote
from urllib.request import (
    Request,
    HTTPPasswordMgrWithDefaultRealm,
    HTTPBasicAuthHandler,
    HTTPDigestAuthHandler,
    build_opener,
)
import cv2
import numpy as np
from kivy.app import App
from kivy.clock import Clock, mainthread
from kivy.core.window import Window
from kivy.graphics import Color, RoundedRectangle, RenderContext, Line, Triangle, Ellipse, Rectangle
from kivy.uix.widget import Widget
from kivy.graphics.texture import Texture
from kivy.metrics import dp
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.gridlayout import GridLayout
from kivy.uix.floatlayout import FloatLayout
from kivy.uix.scrollview import ScrollView
from kivy.uix.screenmanager import ScreenManager, Screen, NoTransition
from kivy.uix.label import Label
from kivy.uix.button import Button as _KivyButton
from kivy.uix.textinput import TextInput
from kivy.uix.spinner import Spinner
from kivy.uix.image import Image as KivyImage
from kivy.utils import platform
from kivy.vector import Vector

Window.softinput_mode = "below_target"
if platform != "android":
    Window.size = (412, 860)
try:
    from ffpyplayer.player import MediaPlayer as FFMediaPlayer
    FFPYPLAYER_AVAILABLE = True
except Exception:
    FFPYPLAYER_AVAILABLE = False

try:
    from audiostream import get_input
    AUDIOSTREAM_AVAILABLE = True
except Exception:
    AUDIOSTREAM_AVAILABLE = False

if platform == "android":
    from android.permissions import request_permissions, Permission
    request_permissions([
        Permission.INTERNET,
        Permission.ACCESS_NETWORK_STATE,
        Permission.ACCESS_WIFI_STATE,
        Permission.RECORD_AUDIO,
        Permission.MODIFY_AUDIO_SETTINGS,
        Permission.WRITE_EXTERNAL_STORAGE,
        Permission.READ_EXTERNAL_STORAGE,
    ])
MAX_CAMERAS = 16
# Show video in a real Android TextureView laid over the Kivy surface (reliable). If creating it
# fails, the player automatically falls back to the Kivy/OES texture path.
USE_NATIVE_VIEW = True

BRAND_PRESETS = {
    "Select Brand Preset...": ("", ""),
    "TP-Link Tapo (HD)": ("/stream1", "2020"),
    "TP-Link Tapo (SD)": ("/stream2", "2020"),
    "CP Plus / Dahua (Main)": ("/cam/realmonitor?channel=1&subtype=0", "8000"),
    "CP Plus / Dahua (Sub)": ("/cam/realmonitor?channel=1&subtype=1", "8000"),
    "Hikvision (Main)": ("/Streaming/Channels/101", "80"),
    "Yoosee / CamHi (Generic)": ("/onvif1", "5000"),
    "V380 / V380 Pro": ("/live/ch00_1", "8899"),
    "Tuya / Smart Life": ("/cam/realmonitor?channel=1&subtype=0", "8000"),
    "Custom Path": ("", ""),
}

COMMON_RTSP_PATHS = [
    "/stream1", "/stream2", "/onvif1", "/live/ch00_1",
    "/cam/realmonitor?channel=1&subtype=0",
    "/cam/realmonitor?channel=1&subtype=1",
    "/Streaming/Channels/101", "/h264Preview_01_main",
]

# ---------------------------------------------------------------- pill buttons
def _make_clear_png():
    """Tiny fully transparent PNG: replaces Kivy's square button background so our pill shows instead."""
    import zlib, struct, tempfile
    raw = b"\x00" + b"\x00\x00\x00\x00"

    def chunk(t, d):
        c = struct.pack(">I", len(d)) + t + d
        return c + struct.pack(">I", zlib.crc32(t + d) & 0xffffffff)
    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 6, 0, 0, 0)) \
        + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b"")
    path = os.path.join(tempfile.gettempdir(), "clear_btn_v1.png")
    with open(path, "wb") as f:
        f.write(png)
    return path


try:
    _CLEAR_PNG = _make_clear_png()
except Exception as _e:
    print("clear png failed:", _e)
    _CLEAR_PNG = None


_WHITE_TEX = []


def _white_tex():
    # explicit white texture: without it Kivy may reuse the previously bound text texture
    if not _WHITE_TEX:
        from kivy.graphics.texture import Texture
        t = Texture.create(size=(1, 1), colorfmt="rgba")
        t.blit_buffer(b"\xff\xff\xff\xff", colorfmt="rgba", bufferfmt="ubyte")
        _WHITE_TEX.append(t)
    return _WHITE_TEX[0]


import weakref
_ALL_BUTTONS = weakref.WeakSet()
_ALL_INPUTS = weakref.WeakSet()
BUTTON_SHAPE = ["pill"]          # "pill" (default), "box" (the older square look) or "colorful" (pill + bright colours)
_PALETTE = [(0.90, 0.31, 0.42, 1), (0.93, 0.55, 0.13, 1), (0.16, 0.66, 0.52, 1),
            (0.52, 0.40, 0.90, 1), (0.14, 0.60, 0.90, 1), (0.88, 0.36, 0.70, 1)]
import itertools
_PAL_CTR = itertools.count()


def is_colorful():
    return BUTTON_SHAPE[0] == "colorful"


def card_tint(dark, camera=False):
    """Card / panel colour in the Colorful theme (None = use the normal colours)."""
    if not is_colorful():
        return None
    if dark:
        return (0.18, 0.14, 0.31, 1)
    return (1.0, 0.90, 0.86, 1) if camera else (1.0, 0.97, 0.93, 1)


def window_tint(dark):
    return (0.09, 0.07, 0.17, 1) if dark else (1.0, 0.95, 0.90, 1)
_BOX_TEX = {"background_normal": "atlas://data/images/defaulttheme/button",
            "background_down": "atlas://data/images/defaulttheme/button_pressed",
            "background_disabled_normal": "atlas://data/images/defaulttheme/button_disabled",
            "background_disabled_down": "atlas://data/images/defaulttheme/button_disabled_pressed"}


def set_button_shape(shape):
    """Switch every button and text box between 'pill' and 'box' looks (live)."""
    BUTTON_SHAPE[0] = shape if shape in ("box", "colorful") else "pill"
    for b in list(_ALL_BUTTONS):
        try:
            b.apply_shape()
        except Exception as exc:
            print("shape failed:", exc)
    for t in list(_ALL_INPUTS):
        try:
            t._upd()
        except Exception:
            pass


class Button(_KivyButton):
    """Every button in the app is a pill (fully rounded ends). The colour still comes from background_color,
    so all theme / toggle code keeps working. If anything fails it silently stays a normal button."""
    def __init__(self, **kw):
        want_pill = bool(_CLEAR_PNG) and not kw.get("background_normal", None) == ""
        self._bgdef = "background_color" not in kw      # no colour given -> plain neutral button
        self._pal = next(_PAL_CTR) % len(_PALETTE)
        if want_pill and self._bgdef:
            kw["background_color"] = (0.22, 0.25, 0.30, 1)
        if want_pill:
            kw["background_normal"] = _CLEAR_PNG
            kw["background_down"] = _CLEAR_PNG
            kw["background_disabled_normal"] = _CLEAR_PNG
            kw["background_disabled_down"] = _CLEAR_PNG
        super().__init__(**kw)
        self._pill = False
        if want_pill:
            try:
                with self.canvas.before:
                    self._pcol = Color(*self.background_color)
                    self._prr = RoundedRectangle(pos=self.pos, size=self.size, radius=[dp(10)], texture=_white_tex())
                self._pill = True
                _ALL_BUTTONS.add(self)
                self.bind(pos=self._pill_upd, size=self._pill_upd, background_color=self._pill_upd,
                          state=self._pill_upd, disabled=self._pill_upd)
                self.apply_shape()
            except Exception as exc:
                print("pill button failed:", exc)
                self.background_normal = "atlas://data/images/defaulttheme/button"
                self.background_down = "atlas://data/images/defaulttheme/button_pressed"

    def apply_shape(self):
        if not self._pill:
            return
        if BUTTON_SHAPE[0] == "box":
            for k, v in _BOX_TEX.items():
                setattr(self, k, v)
            self.border = (16, 16, 16, 16)
        else:
            for k in _BOX_TEX:
                setattr(self, k, _CLEAR_PNG)
        self._pill_upd()

    def _pill_upd(self, *a):
        r = max(1.0, self.height / 2.0)
        self._prr.pos, self._prr.size, self._prr.radius = self.pos, self.size, [r]
        c = list(self.background_color)
        if is_colorful() and not getattr(self, "_noskin", False) and (max(c[:3]) - min(c[:3])) < 0.2 and c[3] > 0.05:
            c = list(_PALETTE[self._pal][:3]) + [c[3]]        # neutral grey button -> its own bright colour
        if self.state == "down":
            c = [c[0] * 0.7, c[1] * 0.7, c[2] * 0.7, c[3]]
        if self.disabled:
            c[3] = c[3] * 0.5
        if BUTTON_SHAPE[0] == "box":
            c[3] = 0.0            # square look: Kivy's own button picture is used instead of the pill
        self._pcol.rgba = c


def parse_rtsp_safe(url):
    raw = url.strip()
    if "://" not in raw:
        raw = "rtsp://" + raw
    scheme, rest = raw.split("://", 1)
    if "/" in rest:
        authority, path_part = rest.split("/", 1)
        path = "/" + path_part
    else:
        authority, path = rest, "/stream1"
    user, pwd = "", ""
    if "@" in authority:
        userinfo, hostport = authority.rsplit("@", 1)
        if ":" in userinfo:
            u_raw, p_raw = userinfo.split(":", 1)
            user, pwd = unquote(u_raw), unquote(p_raw)
        else:
            user = unquote(userinfo)
    else:
        hostport = authority
    if ":" in hostport:
        host, port_s = hostport.rsplit(":", 1)
        port = int(port_s) if port_s.isdigit() else 554
    else:
        host, port = hostport, 554
    return scheme, host, port, path, user, pwd
def apply_quality_path(path, quality):
    p = path or "/stream1"
    if quality == "SD":
        if p == "/stream1": return "/stream2"
        if p == "/onvif1": return "/onvif2"
        if "subtype=0" in p: return p.replace("subtype=0", "subtype=1")
        if p.endswith("/101"): return p[:-3] + "102"
    else:
        if p == "/stream2": return "/stream1"
        if p == "/onvif2": return "/onvif1"
        if "subtype=1" in p: return p.replace("subtype=1", "subtype=0")
        if p.endswith("/102"): return p[:-3] + "101"
    return p

def build_rtsp_url(ip, port, path, username, password, full_url="", quality="HD"):
    if full_url.strip():
        _, h, pt, pth, u, pw = parse_rtsp_safe(full_url.strip())
        if not u and username.strip():
            u, pw = username.strip(), password
        auth = f"{quote(u, safe='')}:{quote(pw, safe='')}@" if u else ""
        return f"rtsp://{auth}{h}:{pt}{pth}"
    raw_p = path.strip()
    if raw_p.lower().startswith("rtsp://"):
        return build_rtsp_url("", "", "", username, password, raw_p, quality)
    host = ip.strip()
    p_port = int(port) if str(port).isdigit() else 554
    u = username.strip()
    final_p = apply_quality_path(raw_p or "/stream1", quality)
    r_path = final_p if final_p.startswith("/") else f"/{final_p}"
    if not host:
        return ""
    auth = f"{quote(u, safe='')}:{quote(password, safe='')}@" if u else ""
    return f"rtsp://{auth}{host}:{p_port}{r_path}"
def exo_uri_string(url):
    """Build an ExoPlayer-safe RTSP URI string.
    Credentials MUST be percent-encoded, otherwise a password containing '@' or ':'
    makes Android parse the wrong host ("Unable to resolve host")."""
    _, host, port, path, user, pwd = parse_rtsp_safe(url)
    auth = ""
    if user:
        auth = quote(user, safe="") + ":" + quote(pwd, safe="") + "@"
    return f"rtsp://{auth}{host}:{port}{path}"


def _md5(s):
    return hashlib.md5(s.encode("utf-8")).hexdigest()


def rtsp_auth_header(method, uri, user, pwd, www, nc_i=1):
    """Authorization header line (with CRLF) answering a WWW-Authenticate challenge."""
    low = www.lower()
    if low.startswith("basic"):
        tok = base64.b64encode(f"{user}:{pwd}".encode()).decode()
        return f"Authorization: Basic {tok}\r\n"
    if low.startswith("digest"):
        p = dict(re.findall(r'(\w+)="?([^",]+)"?', www[6:]))
        realm, nonce = p.get("realm", ""), p.get("nonce", "")
        ha1 = _md5(f"{user}:{realm}:{pwd}")
        ha2 = _md5(f"{method}:{uri}")
        if "auth" in p.get("qop", ""):
            nc, cn = f"{nc_i:08x}", os.urandom(8).hex()
            resp = _md5(f"{ha1}:{nonce}:{nc}:{cn}:auth:{ha2}")
            return (f'Authorization: Digest username="{user}", realm="{realm}", nonce="{nonce}", '
                    f'uri="{uri}", response="{resp}", qop=auth, nc={nc}, cnonce="{cn}"\r\n')
        resp = _md5(f"{ha1}:{nonce}:{ha2}")
        return (f'Authorization: Digest username="{user}", realm="{realm}", nonce="{nonce}", '
                f'uri="{uri}", response="{resp}"\r\n')
    return ""


def pick_www_auth(head):
    lines = [m.strip() for m in re.findall(r"(?im)^www-authenticate:\s*(.+)$", head)]
    for l in lines:
        if l.lower().startswith("digest"):
            return l
    return lines[0] if lines else ""


def rtsp_describe_ok(host, port, path, user, pwd, timeout=1.5):
    """True if camera answers DESCRIBE 200 for this path (handles Basic + Digest)."""
    try:
        sock = socket.create_connection((host, int(port)), timeout=timeout)
        sock.settimeout(timeout)
        uri = f"rtsp://{host}:{port}{path}"
        www = ""
        for cseq in (1, 2):
            auth = rtsp_auth_header("DESCRIBE", uri, user, pwd, www) if www else ""
            req = f"DESCRIBE {uri} RTSP/1.0\r\nCSeq: {cseq}\r\nAccept: application/sdp\r\n{auth}\r\n"
            sock.sendall(req.encode())
            resp = sock.recv(4096).decode(errors="ignore")
            first = resp.split("\r\n")[0]
            if "200" in first:
                sock.close()
                return True
            if "401" in first and user and cseq == 1:
                www = pick_www_auth(resp)
                if not www:
                    break
                continue
            break
        sock.close()
    except Exception:
        pass
    return False


def get_local_subnet():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "192.168.1.1"

def linear_to_ulaw(pcm_int16):
    BIAS, CLIP = 0x84, 32635
    samples = np.clip(pcm_int16.astype(np.int32), -CLIP, CLIP)
    sign = np.where(samples < 0, 0x80, 0)
    magnitude = np.abs(samples) + BIAS
    exponent = np.zeros_like(magnitude)
    temp = magnitude >> 7
    for exp in range(1, 8):
        exponent = np.where(temp > 0, exp, exponent)
        temp >>= 1
    mantissa = (magnitude >> (exponent + 3)) & 0x0F
    return (~(sign | (exponent << 4) | mantissa) & 0xFF).astype(np.uint8).tobytes()

class StyledCard(BoxLayout):
    def __init__(self, bg_color=(0.11, 0.13, 0.16, 1), radius=12, **kwargs):
        super().__init__(**kwargs)
        self.bg_color = bg_color
        self.radius = dp(radius)
        with self.canvas.before:
            self._col = Color(*self.bg_color)
            self._rect = RoundedRectangle(pos=self.pos, size=self.size, radius=[self.radius])
        self.bind(pos=self._sync_bg, size=self._sync_bg)

    def _sync_bg(self, *args):
        self._rect.pos = self.pos
        self._rect.size = self.size
class IconToggleButton(Button):
    """Crisp vector Speaker / Mic icon with diagonal slash when OFF and sound waves when ON."""
    def __init__(self, kind="speaker", **kwargs):
        super().__init__(text="", **kwargs)
        self._noskin = True            # on/off state is shown by colour, so no Colorful re-colouring
        self.kind = kind
        self.is_on = False
        self.bind(pos=self._redraw, size=self._redraw)
        Clock.schedule_once(lambda dt: self._redraw(), 0)

    def set_state(self, active, on_color):
        self.is_on = bool(active)
        self.background_color = on_color if self.is_on else (0.22, 0.25, 0.30, 1)
        self._redraw()

    def _redraw(self, *args):
        self.canvas.after.clear()
        cx, cy = self.center_x, self.center_y
        with self.canvas.after:
            Color(1, 1, 1, 0.95)
            if self.kind == "speaker":
                RoundedRectangle(pos=(cx - dp(9), cy - dp(4)), size=(dp(5), dp(8)), radius=[dp(1)])
                Triangle(points=[cx - dp(4), cy - dp(4), cx - dp(4), cy + dp(4), cx + dp(3), cy + dp(9)])
                Triangle(points=[cx - dp(4), cy - dp(4), cx + dp(3), cy + dp(9), cx + dp(3), cy - dp(9)])
                if self.is_on:
                    Line(circle=(cx + dp(3), cy, dp(5), -45, 45), width=dp(1.4))
                    Line(circle=(cx + dp(3), cy, dp(9), -45, 45), width=dp(1.4))
            else:
                RoundedRectangle(pos=(cx - dp(3.5), cy - dp(2)), size=(dp(7), dp(11)), radius=[dp(3.5)])
                Line(circle=(cx, cy + dp(1), dp(6.5), 180, 360), width=dp(1.4))
                Line(points=[cx, cy - dp(5.5), cx, cy - dp(10)], width=dp(1.4))
                Line(points=[cx - dp(5), cy - dp(10), cx + dp(5), cy - dp(10)], width=dp(1.4))
            if not self.is_on:
                Color(0.95, 0.32, 0.32, 1)
                Line(points=[cx - dp(10), cy + dp(10), cx + dp(10), cy - dp(10)], width=dp(1.8))
OES_VIDEO_FS = """
#extension GL_OES_EGL_image_external : require
#ifdef GL_ES
precision highp float;
#endif
varying vec4 frag_color;
varying vec2 tex_coord0;
uniform samplerExternalOES texture0;
void main (void) {
    gl_FragColor = frag_color * texture2D(texture0, tex_coord0);
}
"""

DEFAULT_VIDEO_FS = """
$HEADER$
void main (void) {
    gl_FragColor = frag_color * texture2D(texture0, tex_coord0);
}
"""


class VideoSurface(Widget):
    """Draws a texture (normal or Android external-OES) letter-boxed inside the widget.
    NOTE: the RenderContext must be created BEFORE Widget.__init__ (the old code replaced
    Image.canvas afterwards, which wiped the Rectangle -> nothing was ever drawn)."""

    def __init__(self, **kwargs):
        self.canvas = RenderContext(use_parent_projection=True, use_parent_modelview=True)
        with self.canvas:
            self._col = Color(1, 1, 1, 0)
            self._rect = Rectangle(pos=(0, 0), size=(1, 1))
        super().__init__(**kwargs)
        self._oes = False
        self._aspect = (16.0, 9.0)
        self.bind(pos=self._layout, size=self._layout)
        self._layout()

    def _layout(self, *args):
        w, h = self.size
        tw, th = self._aspect
        if w <= 0 or h <= 0 or tw <= 0 or th <= 0:
            return
        s = min(w / tw, h / th)
        rw, rh = tw * s, th * s
        self._rect.pos = (self.x + (w - rw) / 2.0, self.y + (h - rh) / 2.0)
        self._rect.size = (rw, rh)

    def set_aspect(self, w, h):
        if w and h:
            self._aspect = (float(w), float(h))
            self._layout()

    def set_texture(self, tex, oes=False):
        if oes != self._oes:
            self._oes = oes
            self.canvas.shader.fs = OES_VIDEO_FS if oes else DEFAULT_VIDEO_FS
        if self._rect.texture is not tex:
            self._rect.texture = tex
            if not oes:
                self.set_aspect(tex.width, tex.height)
        self._col.a = 1
        self.canvas.ask_update()

    def hide(self):
        self._col.a = 0


if platform == "android":
    from android.runnable import run_on_ui_thread
    from jnius import PythonJavaClass, java_method

    class SoftFirstSelector(PythonJavaClass):
        """Tells ExoPlayer to try the phone's SOFTWARE video decoders before the (sometimes stuck) hardware one."""
        __javainterfaces__ = ["androidx/media3/exoplayer/mediacodec/MediaCodecSelector"]
        __javacontext__ = "app"

        @java_method("(Ljava/lang/String;ZZ)Ljava/util/List;")
        def getDecoderInfos(self, mime, secure, tunneling):
            from jnius import autoclass
            Sel = autoclass("androidx.media3.exoplayer.mediacodec.MediaCodecSelector")
            base = Sel.DEFAULT.getDecoderInfos(mime, secure, tunneling)
            try:
                soft, hard = [], []
                for i in range(base.size()):
                    inf = base.get(i)
                    (soft if inf.softwareOnly else hard).append(inf)
                out = autoclass("java.util.ArrayList")()
                for inf in soft + hard:
                    out.add(inf)
                return out
            except BaseException as exc:
                print("SoftFirstSelector:", exc)
                return base

    class ExoPlayerEventListener(PythonJavaClass):
        __javainterfaces__ = ["androidx/media3/common/Player$Listener"]
        __javacontext__ = "app"

        def __init__(self, on_state_cb, on_err_cb, on_size_cb=None):
            super().__init__()
            self.on_state_cb = on_state_cb
            self.on_err_cb = on_err_cb
            self.on_size_cb = on_size_cb

        @java_method("(I)V")
        def onPlaybackStateChanged(self, state):
            self.on_state_cb(int(state))

        @java_method("(Landroidx/media3/common/PlaybackException;)V")
        def onPlayerError(self, error):
            code, cmsg, emsg = "", "", ""
            try:
                code = str(error.getErrorCodeName())
            except Exception:
                pass
            try:
                cause = error.getCause()
                if cause is not None and cause.getMessage():
                    cmsg = str(cause.getMessage())
            except Exception:
                pass
            try:
                emsg = str(error.getMessage() or "")
            except Exception:
                pass
            detail = cmsg or emsg or "PlaybackError"
            try:
                c2 = error.getCause()
                chain = []
                for _ in range(4):
                    c2 = c2.getCause() if c2 is not None else None
                    if c2 is None:
                        break
                    if c2.getMessage():
                        chain.append(str(c2.getMessage()))
                if chain:
                    detail += " <- " + " <- ".join(chain)
            except Exception:
                pass
            if code:
                detail = f"{detail} [{code}]"
            self.on_err_cb(detail)

        @java_method("(Landroidx/media3/common/VideoSize;)V")
        def onVideoSizeChanged(self, size):
            try:
                if self.on_size_cb:
                    self.on_size_cb(int(size.width), int(size.height))
            except Exception:
                pass
else:
    def run_on_ui_thread(fn):
        return fn

# ---------------------------------------------------------------------------------------------
#  Video recording: re-assemble the camera's RTP video (H.264 / H.265) and write it to an MP4
# ---------------------------------------------------------------------------------------------
def g711_to_pcm16(data, codec):
    """G.711 A-law / mu-law bytes -> 16-bit little-endian PCM bytes."""
    a = np.frombuffer(data, dtype=np.uint8).astype(np.int32)
    if codec == "pcma":
        a = a ^ 0x55
        t = (a & 0x0F) << 4
        seg = (a & 0x70) >> 4
        t = np.where(seg == 0, t + 8, np.where(seg == 1, t + 0x108, (t + 0x108) << np.maximum(seg - 1, 0)))
        out = np.where(a & 0x80, t, -t)
    else:
        u = (~a) & 0xFF
        t = (((u & 0x0F) << 3) + 0x84) << ((u & 0x70) >> 4)
        out = np.where(u & 0x80, 0x84 - t, t - 0x84)
    return out.astype("<i2").tobytes()


def aac_au_frames(p, sizelen=13, idxlen=3):
    """RTP payload of MPEG4-GENERIC (AAC-hbr) -> list of raw AAC frames."""
    if len(p) < 4:
        return []
    hl = struct.unpack("!H", p[:2])[0]
    unit = sizelen + idxlen
    n = hl // unit
    hbytes = (hl + 7) // 8
    bits = int.from_bytes(p[2:2 + hbytes], "big")
    total = hbytes * 8
    off, out = 2 + hbytes, []
    for i in range(n):
        v = (bits >> (total - (i + 1) * unit)) & ((1 << unit) - 1)
        sz = v >> idxlen
        f = p[off:off + sz]
        off += sz
        if len(f) == sz and sz > 0:
            out.append(bytes(f))
    return out


def sdp_audio_desc(sdp_text):
    m = re.search(r"(?m)^m=audio\s+\d+\s+\S+\s+(\d+)", sdp_text)
    if not m:
        return "none"
    r = re.search(r"(?m)^a=rtpmap:%s\s+(\S+)" % m.group(1), sdp_text)
    return f"PT{m.group(1)} " + (r.group(1) if r else "static")


def parse_sdp_audio(sdp_text):
    """-> dict(pt, codec, rate) for the first audio track if it is G.711, else None."""
    m = re.search(r"(?m)^m=audio\s+\d+\s+\S+\s+(\d+)", sdp_text)
    if not m:
        return None
    pt = int(m.group(1))
    r = re.search(r"(?m)^a=rtpmap:%d\s+([A-Za-z0-9\-]+)/(\d+)" % pt, sdp_text)
    name = r.group(1).upper() if r else {8: "PCMA", 0: "PCMU"}.get(pt, "")
    rate = int(r.group(2)) if r else 8000
    codec = {"PCMA": "pcma", "PCMU": "pcmu"}.get(name)
    if codec:
        return {"pt": pt, "codec": codec, "rate": rate}
    if name in ("MPEG4-GENERIC", "AAC", "MP4A-LATM") and name == "MPEG4-GENERIC":
        f = re.search(r"(?m)^a=fmtp:%d\s+(.*)$" % pt, sdp_text)
        cfg = re.search(r"config=([0-9A-Fa-f]+)", f.group(1)) if f else None
        sl = re.search(r"sizelength=(\d+)", f.group(1)) if f else None
        il = re.search(r"indexlength=(\d+)", f.group(1)) if f else None
        ch = re.search(r"(?m)^a=rtpmap:%d\s+\S+/\d+/(\d+)" % pt, sdp_text)
        if cfg and (not sl or sl.group(1) == "13") and (not il or il.group(1) == "3"):
            return {"pt": pt, "codec": "aac", "rate": rate, "ch": int(ch.group(1)) if ch else 1,
                    "config": bytes.fromhex(cfg.group(1))}
    return None


class RtpVideoRecorder:
    """Fed with the interleaved RTP frames that pass through the local relay.
    Depacketises H.264 / H.265 into Annex-B access units and hands them to `sink`
    (sink.start(codec, w, h, csd_list), sink.write(data, pts_us, is_key), sink.close())."""
    START = b"\x00\x00\x00\x01"

    def __init__(self, codec, pt, sink, w=0, h=0, sets=None, audio=None):
        self.codec, self.pt, self.sink = codec, pt, sink
        self.audio = audio if (audio and audio.get("codec") in ("pcma", "pcmu", "aac")) else None
        self.t0 = 0.0
        self.audio_pkts = 0
        self.w, self.h = w or 1920, h or 1080
        self.ps = dict(sets or {})          # 'vps' / 'sps' / 'pps' -> raw NAL bytes
        self.au, self.cur_ts, self.fu, self.key = [], None, None, False
        self.started, self.ts0, self.frames = False, None, 0
        self.failed = ""
        self.closed = False
        self.lock = threading.Lock()

    # ---- input -------------------------------------------------------------------------
    def feed(self, frame):
        if self.closed or self.failed:
            return
        try:
            with self.lock:
                self._feed(frame)
        except BaseException as exc:
            self.failed = (type(exc).__name__ + ": " + str(exc))[:70]
            self._close_sink()

    def _feed(self, frame):
        if len(frame) < 16 or frame[0] != 0x24 or frame[1] % 2:
            return                                   # not an RTP (even) interleaved channel
        pkt = frame[4:]
        if pkt[0] >> 6 != 2:
            return
        ptype = pkt[1] & 0x7F
        if ptype != self.pt:
            if self.audio and ptype == self.audio["pt"] and self.started:
                self._feed_audio(pkt)
            return
        marker = pkt[1] >> 7
        ts = struct.unpack("!I", pkt[4:8])[0]
        off = 12 + 4 * (pkt[0] & 0x0F)
        if pkt[0] & 0x10:
            off += 4 + 4 * struct.unpack("!H", pkt[off + 2:off + 4])[0]
        end = len(pkt) - (pkt[-1] if pkt[0] & 0x20 else 0)
        payload = pkt[off:end]
        if not payload:
            return
        if self.cur_ts is not None and ts != self.cur_ts:
            self._flush()
        self.cur_ts = ts
        if self.codec == "h264":
            self._depay_h264(payload)
        else:
            self._depay_h265(payload)
        if marker:
            self._flush()

    def _feed_audio(self, pkt):
        try:
            off = 12 + 4 * (pkt[0] & 0x0F)
            if pkt[0] & 0x10:
                off += 4 + 4 * struct.unpack("!H", pkt[off + 2:off + 4])[0]
            end = len(pkt) - (pkt[-1] if pkt[0] & 0x20 else 0)
            self.audio_pkts += 1
            now = int((time.time() - self.t0) * 1000000)
            if self.audio["codec"] == "aac":
                for fr in aac_au_frames(pkt[off:end]):
                    self.sink.audio_aac(fr, now)
                return
            pcm = g711_to_pcm16(pkt[off:end], self.audio["codec"])
            if pcm:
                self.sink.audio(pcm, now)
        except BaseException as exc:
            print("rec audio off:", exc)
            self.audio = None

    def _depay_h264(self, p):
        t = p[0] & 0x1F
        if 1 <= t <= 23:
            self._nal(p)
        elif t == 24:                                # STAP-A
            i = 1
            while i + 2 <= len(p):
                n = struct.unpack("!H", p[i:i + 2])[0]
                self._nal(p[i + 2:i + 2 + n])
                i += 2 + n
        elif t == 28 and len(p) > 2:                 # FU-A
            hdr = p[1]
            if hdr & 0x80:
                self.fu = bytearray([(p[0] & 0xE0) | (hdr & 0x1F)])
            if self.fu is not None:
                self.fu += p[2:]
                if hdr & 0x40:
                    self._nal(bytes(self.fu))
                    self.fu = None

    def _depay_h265(self, p):
        if len(p) < 3:
            return
        t = (p[0] >> 1) & 0x3F
        if t < 48:
            self._nal(p)
        elif t == 48:                                # AP
            i = 2
            while i + 2 <= len(p):
                n = struct.unpack("!H", p[i:i + 2])[0]
                self._nal(p[i + 2:i + 2 + n])
                i += 2 + n
        elif t == 49:                                # FU
            fuh = p[2]
            if fuh & 0x80:
                self.fu = bytearray([(p[0] & 0x81) | ((fuh & 0x3F) << 1), p[1]])
            if self.fu is not None:
                self.fu += p[3:]
                if fuh & 0x40:
                    self._nal(bytes(self.fu))
                    self.fu = None

    def _nal(self, nal):
        if not nal:
            return
        if self.codec == "h264":
            t = nal[0] & 0x1F
            if t == 7:
                self.ps["sps"] = bytes(nal)
            elif t == 8:
                self.ps["pps"] = bytes(nal)
            elif t == 5:
                self.key = True
        else:
            t = (nal[0] >> 1) & 0x3F
            if t == 32:
                self.ps["vps"] = bytes(nal)
            elif t == 33:
                self.ps["sps"] = bytes(nal)
            elif t == 34:
                self.ps["pps"] = bytes(nal)
            elif 16 <= t <= 21:
                self.key = True
        self.au.append(self.START + bytes(nal))

    # ---- output ------------------------------------------------------------------------
    def _csd(self):
        S = self.START
        if self.codec == "h264":
            if "sps" in self.ps and "pps" in self.ps:
                return [S + self.ps["sps"], S + self.ps["pps"]]
        elif all(k in self.ps for k in ("vps", "sps", "pps")):
            return [S + self.ps["vps"] + S + self.ps["sps"] + S + self.ps["pps"]]
        return None

    def _flush(self):
        au, key, ts = self.au, self.key, self.cur_ts
        self.au, self.key, self.cur_ts, self.fu = [], False, None, None
        if not au:
            return
        data = b"".join(au)
        if not self.started:
            csd = self._csd()
            if not (key and csd):
                return                               # wait for a key frame with parameter sets
            self.sink.start(self.codec, self.w, self.h, csd, self.audio)
            self.started, self.ts0, self.t0 = True, ts, time.time()
        pts = ((ts - self.ts0) & 0xFFFFFFFF) * 1000000 // 90000
        self.sink.write(data, pts, key)
        self.frames += 1

    def _close_sink(self):
        try:
            self.sink.close()
        except BaseException:
            pass

    def close(self):
        with self.lock:
            if self.closed:
                return
            self.closed = True
            self._close_sink()


_JNI_LOCK = threading.RLock()      # two cameras recording at once must not talk to MediaCodec/MediaMuxer at the same instant


class MuxerSink:
    """Android MediaMuxer writer: video as-is, G.711 audio re-encoded to AAC (falls back to video only)."""
    def __init__(self, path):
        self.path = path
        self.mux = None
        self.vtrack = -1
        self.atrack = -1
        self.started = False
        self.enc = None
        self.pending = []
        self.t_start = 0.0
        self.last_a = -1
        self.aac_out = 0
        self.pcm_in = 0
        self.pcm_drop = 0
        self.enc_err = ""
        self.audio_state = "no audio"

    def start(self, codec, w, h, csd, audio=None):
        with _JNI_LOCK:
            self._start(codec, w, h, csd, audio)

    def _start(self, codec, w, h, csd, audio=None):
        from jnius import autoclass
        MediaMuxer = autoclass("android.media.MediaMuxer")
        MediaFormat = autoclass("android.media.MediaFormat")
        self.ByteBuffer = autoclass("java.nio.ByteBuffer")
        self.info = autoclass("android.media.MediaCodec$BufferInfo")()
        self.ainfo = autoclass("android.media.MediaCodec$BufferInfo")()
        self.mux = MediaMuxer(self.path, 0)          # 0 = MPEG_4
        fmt = MediaFormat.createVideoFormat("video/avc" if codec == "h264" else "video/hevc", int(w), int(h))
        for i, blob in enumerate(csd):
            fmt.setByteBuffer("csd-%d" % i, self.ByteBuffer.wrap(blob))
        self.vtrack = self.mux.addTrack(fmt)
        self.t_start = time.time()
        if audio and audio["codec"] == "aac":
            try:
                afmt = MediaFormat.createAudioFormat("audio/mp4a-latm", int(audio["rate"]), int(audio.get("ch", 1)))
                afmt.setByteBuffer("csd-0", self.ByteBuffer.wrap(audio["config"]))
                self.atrack = self.mux.addTrack(afmt)
            except BaseException as exc:
                print("AAC passthrough unavailable, video only:", exc)
                self.atrack = -1
        elif audio:
            audio_rate = audio["rate"]
            try:
                MediaCodec = autoclass("android.media.MediaCodec")
                self.MediaCodec = MediaCodec
                afmt = MediaFormat.createAudioFormat("audio/mp4a-latm", int(audio_rate), 1)
                afmt.setInteger("aac-profile", 2)
                afmt.setInteger("bitrate", 32000)
                afmt.setInteger("max-input-size", 16384)
                enc = None
                for nm in ("c2.android.aac.encoder", "OMX.google.aac.encoder"):   # software first: hardware allows only one
                    try:
                        enc = MediaCodec.createByCodecName(nm)
                        enc.configure(afmt, None, None, 1)   # 1 = CONFIGURE_FLAG_ENCODE
                        enc.start()
                        break
                    except BaseException as e1:
                        self.enc_err = (nm + ": " + str(e1))[:60]
                        print("AAC encoder", nm, "failed:", e1)
                        try:
                            enc.release()
                        except BaseException:
                            pass
                        enc = None
                if enc is None:
                    enc = MediaCodec.createEncoderByType("audio/mp4a-latm")
                    enc.configure(afmt, None, None, 1)
                    enc.start()
                self.enc = enc
                self.audio_state = "encoder starting"
            except BaseException as exc:
                print("AAC encoder unavailable, video only:", exc)
                self.enc = None
        if self.enc is None:
            self._begin()

    def audio_aac(self, frame, pts_us):
        if not self.started or self.atrack < 0 or pts_us <= self.last_a:
            return
        self.last_a = pts_us
        self.ainfo.set(0, len(frame), int(pts_us), 0)
        self.mux.writeSampleData(self.atrack, self.ByteBuffer.wrap(frame), self.ainfo)

    def _begin(self):
        if self.started:
            return
        self.mux.start()
        self.started = True
        for d, p, k in self.pending:
            self._write_video(d, p, k)
        self.pending = []

    def _write_video(self, data, pts_us, key):
        self.info.set(0, len(data), int(pts_us), 1 if key else 0)
        self.mux.writeSampleData(self.vtrack, self.ByteBuffer.wrap(data), self.info)

    def write(self, data, pts_us, key):
        with _JNI_LOCK:
            self._write(data, pts_us, key)

    def _write(self, data, pts_us, key):
        if not self.started:
            if self.enc is not None and time.time() - self.t_start > 8.0:
                self.audio_state = "encoder gave no output in 8 s - video only"
                self.enc = None                      # audio never produced output: continue without it
                self._begin()
            else:
                self.pending.append((data, pts_us, key))
                if len(self.pending) > 600:
                    self.pending.pop(0)
                return
        if self.started:
            self._write_video(data, pts_us, key)

    def audio(self, pcm, pts_us):
        with _JNI_LOCK:
            self._audio(pcm, pts_us)

    def _audio(self, pcm, pts_us):
        enc = self.enc
        if enc is None:
            return
        i = enc.dequeueInputBuffer(0)
        if i < 0:
            self.pcm_drop += 1
        if i >= 0:
            self.pcm_in += 1
            buf = enc.getInputBuffer(i)
            buf.clear()
            buf.put(pcm)
            enc.queueInputBuffer(i, 0, len(pcm), int(pts_us), 0)
        while True:
            o = enc.dequeueOutputBuffer(self.ainfo, 0)
            if o == -2:                              # INFO_OUTPUT_FORMAT_CHANGED
                if self.atrack < 0:
                    self.atrack = self.mux.addTrack(enc.getOutputFormat())
                    self.audio_state = "audio OK (AAC)"
                    self._begin()
            elif o >= 0:
                try:
                    if self.started and self.atrack >= 0 and not (self.ainfo.flags & 2) and self.ainfo.size > 0 \
                            and self.ainfo.presentationTimeUs > self.last_a:
                        self.last_a = self.ainfo.presentationTimeUs
                        self.aac_out += 1
                        self.mux.writeSampleData(self.atrack, enc.getOutputBuffer(o), self.ainfo)
                finally:
                    enc.releaseOutputBuffer(o, False)
            else:
                break

    def close(self):
        with _JNI_LOCK:
            self._close()

    def _close(self):
        e, self.enc = self.enc, None
        if e is not None:
            for m in ("stop", "release"):
                try:
                    getattr(e, m)()
                except BaseException:
                    pass
        m_, self.mux = self.mux, None
        if m_ is None:
            return
        try:
            if self.started:
                m_.stop()
        except BaseException as exc:
            print("MuxerSink stop:", exc)
        try:
            m_.release()
        except BaseException:
            pass


def parse_sdp_video(sdp_text):
    """-> dict(codec, pt, sets) for the first video track of an SDP, or None."""
    m = re.search(r"(?m)^m=video\s+\d+\s+\S+\s+(\d+)", sdp_text)
    if not m:
        return None
    pt = int(m.group(1))
    r = re.search(r"(?m)^a=rtpmap:%d\s+([A-Za-z0-9\-]+)/" % pt, sdp_text)
    name = (r.group(1) if r else "").upper()
    codec = "h265" if name in ("H265", "HEVC") else "h264" if name == "H264" else None
    sets = {}
    try:
        f = re.search(r"(?m)^a=fmtp:%d\s+(.*)$" % pt, sdp_text)
        if f and codec == "h264":
            pm = re.search(r"sprop-parameter-sets=([^;\s]+)", f.group(1))
            if pm:
                items = pm.group(1).split(",")
                if len(items) >= 2:
                    sets["sps"], sets["pps"] = base64.b64decode(items[0]), base64.b64decode(items[1])
        elif f and codec == "h265":
            for key, k2 in (("sprop-vps", "vps"), ("sprop-sps", "sps"), ("sprop-pps", "pps")):
                pm = re.search(key + r"=([^;\s]+)", f.group(1))
                if pm:
                    sets[k2] = base64.b64decode(pm.group(1))
    except Exception:
        sets = {}
    return {"codec": codec, "pt": pt, "sets": sets}


# ---------------------------------------------------------------------------------------------
#  Plain-language explanations for every message the app can show (used by "Need Help?")
# ---------------------------------------------------------------------------------------------
ERROR_HELP = [
    (("can't confirm", "cannot confirm", "not confirmed"), "View sent, but the camera cannot confirm it moved",
     "Some cameras (for example CP Plus) accept the 'go to View' command but never report where they point, "
     "so the app cannot check that the camera really moved.",
     "Check yourself: aim at spot A, hold View 1 until it says saved, aim at spot B, tap View 1 and see if the camera "
     "returns to A. Settings (gear) > PTZ / views test explains it. If it does not move, that camera does not support views."),
    (("rec failed", "rec stopped"), "Recording stopped",
     "Either the video stream dropped for a moment (Wi-Fi or the camera restarting) or the phone could not write the file. "
     "The text after 'Rec failed:' names the technical reason.",
     "If the stream dropped, the app starts a NEW recording file by itself when the picture is back. "
     "If it says 'Rec failed', check free storage and tell me the exact message."),
    (("decoder init", "decoder_init"), "Phone's video chip refused to start (decoder init failed)",
     "Every camera picture is decoded by a small video chip in your phone. Sometimes that chip is busy or stuck (many reconnects, "
     "other apps using video, two or three cameras at once) and says 'init failed'. It is the phone, not the camera or the password.",
     "The app retries by itself and now switches to the phone's software decoder (slower but reliable). "
     "If it keeps happening: close other video apps, lower the camera to 1080p/H.264 or tap HD to switch to SD, or close and re-open this app."),
    (("not reachable", "wrong ip"), "Camera not found at that address",
     "The phone could not open a connection to the camera's IP address and port.",
     "Check the IP and port in Setup, that the camera is on and that the phone is on the same Wi-Fi. "
     "Find the IP in the camera's app (Device Info) or your router's device list, or use Scan Wi-Fi."),
    (("key frame",), "Recording is warming up (waiting for key frame)",
     "A video file can only start on a 'key frame' (a full picture). The camera sends one every 1-4 seconds.",
     "Nothing to do - normal. Recording starts by itself within a few seconds and the button then shows a timer."),
    (("urlopen", "camera control", "onvif"), "Camera control (PTZ) could not be reached",
     "'urlopen error' means the camera did not answer the move command on the ONVIF port (timed out or refused).",
     "Open Need Help, choose the right PTZ port (CP Plus 8000, Tapo 2020) and tap Save PTZ & Retry. Check ONVIF is on in the camera's app "
     "(CP Plus: Settings > Onvif) and that the phone is on the same Wi-Fi."),
    (("did not move", "cannot save positions", "camera refused onvif"), "This camera does not support saved views",
     "The camera accepted the command but would not store or return to a position.",
     "Use the arrow buttons to aim the camera. Saved views only work on cameras that support ONVIF presets or absolute positioning."),
    (("401", "unauthor", "wrong login"), "Wrong user name or password (401)",
     "The camera answered 'who are you?' and rejected the login.",
     "Open Setup and re-type the user name and password (tap Show to check for typos). Use the CAMERA account you "
     "created in the camera's own app (Tapo: Settings > Advanced > Camera Account), not your cloud/email login."),
    (("403", "forbidden"), "Camera said 'Forbidden' (403)",
     "The camera understood you but refused to start a video session. This usually means too many people/apps are "
     "already watching, or an old session from this phone has not expired yet.",
     "Close the camera's official app and any other viewer (VLC, NVR). Wait about 30 seconds - this app retries by "
     "itself. If it keeps happening, switch the camera off and on. Also check the camera account is allowed to watch live video."),
    (("404", "not found"), "Video address not found (404)",
     "The camera is reachable, but nothing exists at the stream path you entered.",
     "Open Setup and use Auto-Detect & Play, or pick the brand preset. Typical paths: Tapo /stream1 (HD) or /stream2 (SD); "
     "CP Plus / Dahua use the path shown in the camera's app or QR."),
    (("454", "session not found", "461", "unsupported transport"), "Video session problem (454 / 461)",
     "The camera lost or did not accept the video session type.",
     "Tap Stop, wait a few seconds, tap Play. If it repeats, try the SD button or restart the camera."),
    (("503", "unavailable", "busy"), "Camera is busy (503)",
     "The camera is out of free video connections.",
     "Close other viewers and the official app, wait 30 seconds, tap Play."),
    (("resolve host", "unknownhost", "unable to resolve"), "Camera address not found",
     "The phone cannot turn the address you typed into a network device.",
     "Check the IP address in Setup for typos (e.g. 192.168.1.60). The phone must be on the same Wi-Fi as the camera."),
    (("refused", "econnrefused", "failed to connect", "dial:"), "Camera refused the connection",
     "Nothing answered on that port - the RTSP port is wrong or RTSP is switched off.",
     "Common RTSP ports: 554 (most cameras), CP Plus sometimes 5543/8554. Check the port in Setup or in the camera's app."),
    (("timeout", "timed out", "network_connection_timeout", "unreachable"), "No answer from the camera (timeout)",
     "The phone cannot reach the camera in time.",
     "Make sure the phone is on the SAME Wi-Fi as the camera (not mobile data, a guest network or a VPN). Move closer to the router. "
     "Check that the camera is powered and online in its own app."),
    (("stream ended", "ended"), "Stream ended",
     "The camera or Wi-Fi stopped sending video. The app reconnects automatically (after 4, 8, 15, then every 30 seconds).",
     "If it keeps ending: weak Wi-Fi, camera restarting, or another viewer taking the camera's only slot. "
     "The screen is now kept awake while the app is open."),
    (("error_code_io_unspecified", "io_unspecified"), "General network / camera error",
     "Android could not say exactly what went wrong. The number in front of it tells the real reason.",
     "Look at the number: 401 = wrong login, 403 = camera busy/forbidden, 404 = wrong path. See those entries."),
    (("malformed sdp", "parser", "sdp"), "Camera sent an unusual stream description",
     "Some cameras describe their video in a non-standard way.",
     "Try the SD button (lower quality stream). If it still fails, send me a screenshot."),
    (("decoder", "codec", "mediacodec", "exceeds_capabilities"), "Phone cannot decode this video",
     "The camera video (e.g. 4K or H.265) is too heavy or unsupported for this phone.",
     "Switch the camera to H.264 and 1080p or lower in its own app, or tap HD to switch to the SD stream."),
    (("surface", "gl:", "ui:", "native view"), "Display layer problem inside the app",
     "The part of the app that shows the picture hit an internal error.",
     "Tap Play again. If it stays, close and re-open the app, and send me a screenshot."),
    (("no video frame",), "No picture yet",
     "Snap or Rec was pressed before the first picture arrived.", "Wait until the badge says LIVE, then try again."),
    (("rec:", "recording"), "Recording message",
     "'waiting for key frame' is normal for 1-2 seconds. 'failed' means the phone could not write the video file.",
     "Check phone storage and that the camera uses H.264 or H.265. Videos are saved in Movies and show up in the Gallery."),
    (("ptz",), "PTZ (move camera) problem",
     "The camera did not accept the move command. Wrong ONVIF port, ONVIF switched off, wrong login, or the camera cannot move.",
     "Tap 'Need Help' > choose the brand's PTZ port (Tapo 2020, CP Plus/Dahua 8000, Hikvision/standard 80) > Save PTZ & Retry. "
     "Make sure ONVIF is enabled in the camera app."),
    (("view",), "View (preset) message",
     "'empty - hold to save' means no position is stored yet. 'Going to View' means the command was sent.",
     "Move the camera where you want, then HOLD a View button for 1 second to save. Some cameras (for example some CP Plus models) "
     "accept the command but do not support ONVIF presets - then use their own app for presets."),
    (("talk",), "Two-way talk not available",
     "'no mic-in' / 'private protocol': this camera does not offer standard (ONVIF) two-way audio on the video connection. "
     "Brands like Tapo and CP Plus use their own private talk channel.",
     "Talking works in the camera's official app. Support here needs a traffic capture from that app (ask me how)."),
    (("snap fail", "saved"), "Snapshot message", "'Saved ...' means the picture is in Pictures/Gallery. 'Snap fail' means storage was not writable.",
     "Allow storage/photos permission for the app in Android settings."),
]


ERROR_LOG = []            # [(epoch, camera, message)] oldest first; kept on disk so it survives a restart
_ERR_PATH = [None]


def _err_path():
    if _ERR_PATH[0] is None:
        try:
            _ERR_PATH[0] = os.path.join(App.get_running_app().user_data_dir, "error_log.json")
        except Exception:
            return None
    return _ERR_PATH[0]


def load_error_log():
    try:
        p = _err_path()
        if p and os.path.exists(p):
            with open(p) as f:
                ERROR_LOG[:] = [tuple(x) for x in json.load(f)][-60:]
    except Exception:
        pass


def log_error(cam, msg):
    """Remember a message so it can be read again in App settings > Need Help (even if the pop-up was closed)."""
    try:
        if ERROR_LOG and ERROR_LOG[-1][1] == cam and ERROR_LOG[-1][2] == msg and time.time() - ERROR_LOG[-1][0] < 30:
            return
        ERROR_LOG.append((time.time(), cam, str(msg)[:400]))
        del ERROR_LOG[:-60]
        p = _err_path()
        if p:
            with open(p, "w") as f:
                json.dump(ERROR_LOG, f)
    except Exception:
        pass


def explain_error(msg):
    """-> (title, what, fix) for a status message, or None."""
    low = (msg or "").lower()
    for keys, title, what, fix in ERROR_HELP:
        if any(k in low for k in keys):
            return title, what, fix
    return None


IP_HELP = ("Where to find the camera's IP address:\n"
           "- In the camera's own app: Tapo > Settings > Device Info; EzyKam+ > Settings > Device Information.\n"
           "- In your router's page (list of connected devices).\n"
           "- Or tap Scan Wi-Fi here and pick the camera.")


def tcp_reachable(host, port, timeout=1.6):
    try:
        with socket.create_connection((host, int(port)), timeout=timeout):
            return True
    except Exception:
        return False


COMMON_RTSP_PORTS = [554, 5543, 8554, 8555, 10554, 7447, 555, 1554, 5544, 88, 8888, 9554, 8557]


def rtsp_alive(host, port, timeout=0.9):
    """True only if something at host:port really answers like an RTSP server (not just 'port open')."""
    try:
        with socket.create_connection((host, int(port)), timeout=timeout) as sk:
            sk.settimeout(timeout)
            sk.sendall(("OPTIONS rtsp://%s:%s/ RTSP/1.0\r\nCSeq: 1\r\n\r\n" % (host, port)).encode())
            return sk.recv(64).startswith(b"RTSP/")
    except Exception:
        return False


def find_rtsp_ports(host, deep=False, progress=None):
    """Quick: try the usual RTSP ports.  Deep: try EVERY port 1-65535 of this one camera (about a minute)."""
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=13) as ex:
        res = list(ex.map(lambda p: (p, rtsp_alive(host, p)), COMMON_RTSP_PORTS))
    found = [p for p, ok in res if ok]
    if found or not deep:
        return found
    done = [0]
    todo = [p for p in range(1, 65536) if p not in COMMON_RTSP_PORTS]

    def one(p):
        try:
            with socket.create_connection((host, p), timeout=0.35):
                pass
            ok = rtsp_alive(host, p)
        except Exception:
            ok = False
        done[0] += 1
        if progress and done[0] % 2000 == 0:
            progress(int(done[0] * 100 / len(todo)))
        return p if ok else None
    with ThreadPoolExecutor(max_workers=200) as ex:
        return [p for p in ex.map(one, todo) if p]


def show_info_popup(title, text, actions=None, height=dp(380)):
    """Small modal popup: message + buttons [(label, callback)] + Close."""
    from kivy.uix.popup import Popup
    box = BoxLayout(orientation="vertical", spacing=dp(10), padding=dp(12))
    sv = ScrollView()
    lbl = Label(text=text, halign="left", valign="top", font_size="13sp", size_hint_y=None)
    lbl.bind(width=lambda l, w: setattr(l, "text_size", (w, None)))
    lbl.bind(texture_size=lambda l, ts: setattr(l, "height", ts[1] + dp(8)))
    sv.add_widget(lbl)
    box.add_widget(sv)
    row = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
    pop = Popup(title=title, content=box, size_hint=(0.92, None), height=height)
    for label, cb in (actions or []):
        b = Button(text=label, background_color=(0.16, 0.45, 0.72, 1), font_size="12sp")
        b.bind(on_release=lambda x, cb=cb: (pop.dismiss(), cb()))
        row.add_widget(b)
    b = Button(text="Close", font_size="12sp")
    b.bind(on_release=lambda x: pop.dismiss())
    row.add_widget(b)
    box.add_widget(row)
    theme_popup(pop)
    pop.open()
    return pop


def android_keep_screen_on():
    if platform != "android":
        return
    try:
        from android.runnable import run_on_ui_thread as _r

        @_r
        def _go():
            from jnius import autoclass
            PA = autoclass("org.kivy.android.PythonActivity")
            WLP = autoclass("android.view.WindowManager$LayoutParams")
            PA.mActivity.getWindow().addFlags(WLP.FLAG_KEEP_SCREEN_ON)
        _go()
    except BaseException as exc:
        print("keep screen on failed:", exc)


class _SockReader:
    def __init__(self, sock):
        self.s = sock
        self.buf = b""

    def _fill(self):
        d = self.s.recv(65536)
        if not d:
            raise EOFError()
        self.buf += d

    def read_exact(self, n):
        while len(self.buf) < n:
            self._fill()
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def read_until(self, marker):
        while marker not in self.buf:
            self._fill()
        i = self.buf.index(marker) + len(marker)
        out, self.buf = self.buf[:i], self.buf[i:]
        return out

    def read_message(self):
        while True:
            while not self.buf:
                self._fill()
            if self.buf[:1] in (b"\r", b"\n"):
                self.read_exact(1)
                continue
            break
        if self.buf[:1] == b"$":
            hdr = self.read_exact(4)
            ln = struct.unpack("!H", hdr[2:4])[0]
            return ("frame", hdr + self.read_exact(ln), b"")
        head = self.read_until(b"\r\n\r\n")
        m = re.search(rb"(?i)content-length:\s*(\d+)", head)
        body = self.read_exact(int(m.group(1))) if m else b""
        return ("msg", head, body)


class RtspAuthProxy:
    """Tiny local RTSP relay. ExoPlayer talks to 127.0.0.1 WITHOUT credentials; this relay
    answers the camera's 401 challenge (Basic/Digest) itself. Needed because Media3 1.4.1
    breaks on passwords containing '@' when they are in the URL."""

    def __init__(self, host, port, user, pwd):
        self.host, self.port, self.user, self.pwd = host, int(port), user, pwd
        self.srv = None
        self.lp = 0
        self.closed = False
        self.conns = []
        self.video_info = None
        self.audio_info = None
        self.audio_desc = "unknown"
        self.rec = None

    def start(self):
        self.srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.srv.bind(("127.0.0.1", 0))
        self.srv.listen(4)
        self.lp = self.srv.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()
        return self.lp

    def close(self):
        self.closed = True
        for s in [self.srv] + self.conns:
            try:
                s.close()
            except Exception:
                pass
        self.conns = []

    def _accept(self):
        while not self.closed:
            try:
                c, _ = self.srv.accept()
            except OSError:
                break
            threading.Thread(target=self._handle, args=(c,), daemon=True).start()

    def _prep(self, head, st):
        text = head.decode("latin-1").replace(f"127.0.0.1:{self.lp}", f"{self.host}:{self.port}")
        lines = [l for l in text.split("\r\n") if not l.lower().startswith("authorization:")]
        # lines now ends with two empty strings (blank line terminator)
        parts = lines[0].split(" ")
        if st["www"] and self.user and len(parts) >= 2:
            st["nc"] += 1
            auth = rtsp_auth_header(parts[0], parts[1], self.user, self.pwd, st["www"], st["nc"]).rstrip("\r\n")
            if auth:
                lines.insert(len(lines) - 2, auth)
        return "\r\n".join(lines).encode("latin-1")

    def _handle(self, client):
        try:
            up = socket.create_connection((self.host, self.port), timeout=6)
        except Exception as e:
            print("PROXY: cannot reach camera:", e)
            client.close()
            return
        up.settimeout(None)
        client.settimeout(None)
        self.conns += [client, up]
        st = {"www": "", "nc": 0, "last": None, "replaying": False}
        lock = threading.Lock()
        local = f"127.0.0.1:{self.lp}".encode()
        remote = f"{self.host}:{self.port}".encode()

        def c2s():
            rd = _SockReader(client)
            try:
                while True:
                    kind, head, body = rd.read_message()
                    with lock:
                        if kind == "frame":
                            up.sendall(head)
                            continue
                        st["last"] = (head, body)
                        up.sendall(self._prep(head, st) + body)
            except Exception:
                pass
            finally:
                for s in (client, up):
                    try:
                        s.close()
                    except Exception:
                        pass

        def s2c():
            rd = _SockReader(up)
            try:
                while True:
                    kind, head, body = rd.read_message()
                    if kind == "frame":
                        rec = self.rec
                        if rec is not None:
                            rec.feed(head)
                        client.sendall(head)
                        continue
                    first = head.split(b"\r\n")[0]
                    if b" 401" in first and self.user and not st["replaying"] and st["last"]:
                        www = pick_www_auth(head.decode("latin-1"))
                        if www:
                            with lock:
                                st["www"], st["nc"], st["replaying"] = www, 0, True
                                lh, lb = st["last"]
                                up.sendall(self._prep(lh, st) + lb)
                            continue
                    st["replaying"] = False
                    head = head.replace(remote, local)
                    if body:
                        body = body.replace(remote, local)
                        if b"application/sdp" in head.lower() or body[:2] == b"v=":
                            # Some cameras separate SDP lines with a bare CR; Media3 rejects that
                            # ("Malformed SDP line"). Normalise to CRLF.
                            parts = [l.strip() for l in re.split(rb"\r\n|\r|\n", body) if l.strip()]
                            try:
                                vi = parse_sdp_video(b"\n".join(parts).decode("latin-1"))
                                if vi:
                                    self.video_info = vi
                                self.audio_info = parse_sdp_audio(b"\n".join(parts).decode("latin-1"))
                                self.audio_desc = sdp_audio_desc(b"\n".join(parts).decode("latin-1"))
                            except Exception:
                                pass
                            body = b"\r\n".join(parts) + b"\r\n"
                        head = re.sub(rb"(?i)content-length:\s*\d+", b"Content-Length: " + str(len(body)).encode(), head)
                    client.sendall(head + body)
            except Exception:
                pass
            finally:
                for s in (client, up):
                    try:
                        s.close()
                    except Exception:
                        pass

        threading.Thread(target=c2s, daemon=True).start()
        threading.Thread(target=s2c, daemon=True).start()


class NativeVideoView:
    """A real Android TextureView added above the Kivy GL surface. ExoPlayer renders into it
    directly (setVideoTextureView), so no OES shader / Kivy texture is involved.
    Preferred: the Java helper org.simplecam.VideoPlacer (moves the view without touching Python).
    Fallback: the same thing done through pyjnius (slower to react)."""
    def __init__(self):
        self._view = None
        self.helper = None
        self._java_tried = False
        self.mode = "?"
        self.error = ""
        self._last = "init"
        self._last_t = 0.0
        self._want = None
        self._lp_size = None
        self._pending = False
        self._t_post = 0.0
        self.lat_ms = -1
        self.readback = None

    @property
    def view(self):
        if self.helper is not None:
            try:
                return self.helper.getView()
            except BaseException:
                return None
        return self._view

    @view.setter
    def view(self, v):
        self._view = v

    def create(self):
        if not self._java_tried:
            self._java_tried = True
            try:
                from jnius import autoclass
                Helper = autoclass("org.simplecam.VideoPlacer")
                PythonActivity = autoclass("org.kivy.android.PythonActivity")
                self.helper = Helper(PythonActivity.mActivity)
                self.mode = "java"
            except BaseException as exc:
                self.helper = None
                self.mode = "py"
                print("VideoPlacer (java) not available, using python path:", str(exc)[:80])
        if self.helper is not None:
            try:
                self.helper.create()
                return
            except BaseException as exc:
                print("VideoPlacer.create failed:", exc)
                self.helper = None
                self.mode = "py"
        self._create_py()

    @run_on_ui_thread
    def _create_py(self):
        if self._view is not None:
            return
        try:
            from jnius import autoclass
            PythonActivity = autoclass("org.kivy.android.PythonActivity")
            TextureView = autoclass("android.view.TextureView")
            LP = autoclass("android.widget.FrameLayout$LayoutParams")
            act = PythonActivity.mActivity
            v = TextureView(act)
            v.setClickable(False)
            v.setFocusable(False)
            lp = LP(2, 2)
            lp.gravity = 51  # TOP | LEFT
            act.addContentView(v, lp)
            self._view = v
        except BaseException as exc:
            self.error = (getattr(exc, "innermessage", "") or str(exc))[:60]
            print("NativeVideoView create failed:", self.error)

    def _apply(self, x, y, w, h, visible):
        """Remember the LATEST wanted rect; at most ONE update is queued on the Android UI thread.
        (Build 76 queued ~30 updates/s; when the UI thread was busy the backlog made the video
        trail the layout by several seconds.)"""
        self._want = (int(x), int(y), int(w), int(h), bool(visible))
        if self.helper is not None:
            try:
                self.helper.place(int(x), int(y), int(w), int(h), bool(visible))
                self.readback = (int(x), int(y), int(w), int(h), "J")
                self.lat_ms = 0
                return
            except BaseException as exc:
                self.error = str(exc)[:40]
        if self._pending and time.time() - self._t_post < 2.0:
            return
        self._pending = True
        self._t_post = time.time()
        self._apply_latest()

    @run_on_ui_thread
    def _apply_latest(self):
        self._pending = False
        v = self.view
        want = self._want
        if v is None or want is None:
            return
        x, y, w, h, visible = want
        try:
            from jnius import autoclass
            LP = autoclass("android.widget.FrameLayout$LayoutParams")
            # Size via LayoutParams (only when it changes); POSITION via translation, which is applied
            # at draw time and does not need a layout pass (margins were being applied late/never).
            if (w, h) != self._lp_size:
                lp = LP(w, h)
                lp.gravity = 51  # TOP | LEFT
                lp.leftMargin = 0
                lp.topMargin = 0
                v.setLayoutParams(lp)
                self._lp_size = (w, h)
            v.setTranslationX(float(x))
            v.setTranslationY(float(y))
            v.setVisibility(0 if visible else 4)  # VISIBLE / INVISIBLE
            self.lat_ms = int((time.time() - self._t_post) * 1000)
            self.readback = (int(v.getTranslationX()), int(v.getTranslationY()), w, h)
        except BaseException as exc:
            self.error = str(exc)[:60]
            print("NativeVideoView apply failed:", exc)

    def place(self, rect):
        """rect = (left, top, width, height) in Android pixels, or None to hide."""
        now = time.time()
        if rect == self._last and now - self._last_t < 0.5:
            return
        self._last = rect
        self._last_t = now
        if rect is None:
            self._apply(0, 0, 2, 2, False)
        else:
            self._apply(rect[0], rect[1], rect[2], rect[3], True)

    def hide(self):
        self.place(None)

    def set_zoom(self, z, px, py):
        """Digital zoom/pan of the picture (needs VideoPlacer.setZoom from build 80)."""
        if self.helper is None:
            return False
        try:
            self.helper.setZoom(float(z), float(px), float(py))
            return True
        except BaseException as exc:
            self.error = "zoom: " + str(exc)[:30]
            return False

    @run_on_ui_thread
    def snapshot(self, path, done):
        """Save the current video frame (TextureView.getBitmap) as PNG; done(ok, msg) on main thread."""
        try:
            from jnius import autoclass
            v = self.view
            if v is None:
                raise RuntimeError("no view")
            bmp = v.getBitmap()
            if bmp is None:
                raise RuntimeError("no frame yet")
            FOS = autoclass("java.io.FileOutputStream")
            Fmt = autoclass("android.graphics.Bitmap$CompressFormat")
            fos = FOS(path)
            bmp.compress(Fmt.PNG, 100, fos)
            fos.flush()
            fos.close()
            Clock.schedule_once(lambda dt: done(True, path), 0)
        except BaseException as exc:
            msg = (getattr(exc, "innermessage", "") or str(exc))[:40]
            Clock.schedule_once(lambda dt: done(False, msg), 0)


class AndroidNativeRTSPPlayer:
    """Google Media3 ExoPlayer RTSP -> SurfaceTexture -> Kivy.
    Design rules (learned the hard way):
      * The Surface/SurfaceTexture is created ONCE and reused; it is never released while a
        player may still be decoding into it ("The surface has been released" bug).
      * Every player gets a generation number; callbacks from replaced players are ignored.
    """
    def __init__(self, on_status, on_texture, on_fallback_cv, widget_ref=None):
        self.on_status = on_status
        self.on_texture = on_texture
        self.on_fallback_cv = on_fallback_cv
        self.widget_ref = widget_ref
        self.exo = None
        self.surface_tex = None
        self.surface = None
        self.kivy_tex = None
        self.listener = None
        self.running = False
        self.is_ready = False
        self.muted = True
        self._use_tcp = True
        self._poll_ev = None
        self._last_url = ""
        self.on_size = None
        self._proxy = None
        self.vid_size = (0, 0)
        self.rec = None
        self._prefer_sw = False
        self._sel = None
        self._gen = 0
        self._start_t = 0.0
        self._frames = 0
        self._last_err = ""
        self.use_native = USE_NATIVE_VIEW
        self.nv = None
        self.last_rect = None

    def sync_bounds(self, visible=True):
        pass

    def _ensure_surface(self):
        if self.surface is not None and self.surface_tex is not None:
            try:
                if self.surface.isValid():
                    return
            except Exception:
                pass
            print("SURFACE invalid -> recreating")
            self._free_surface()
        from jnius import autoclass
        SurfaceTexture = autoclass("android.graphics.SurfaceTexture")
        Surface = autoclass("android.view.Surface")
        GL_TEXTURE_EXTERNAL_OES = 0x8D65
        self.kivy_tex = Texture(width=1280, height=720, target=GL_TEXTURE_EXTERNAL_OES, colorfmt="rgba")
        # An external-OES texture is "incomplete" (renders BLACK) unless min/mag filter are
        # LINEAR/NEAREST (no mipmaps) and wrap is CLAMP_TO_EDGE. Set them explicitly.
        try:
            self.kivy_tex.min_filter = "linear"
            self.kivy_tex.mag_filter = "linear"
            self.kivy_tex.wrap = "clamp_to_edge"
        except Exception as e:
            print("kivy tex params:", e)
        try:
            GLES20 = autoclass("android.opengl.GLES20")
            GLES20.glBindTexture(GL_TEXTURE_EXTERNAL_OES, int(self.kivy_tex.id))
            GLES20.glTexParameteri(GL_TEXTURE_EXTERNAL_OES, 0x2801, 0x2601)  # MIN_FILTER = LINEAR
            GLES20.glTexParameteri(GL_TEXTURE_EXTERNAL_OES, 0x2800, 0x2601)  # MAG_FILTER = LINEAR
            GLES20.glTexParameteri(GL_TEXTURE_EXTERNAL_OES, 0x2802, 0x812F)  # WRAP_S = CLAMP_TO_EDGE
            GLES20.glTexParameteri(GL_TEXTURE_EXTERNAL_OES, 0x2803, 0x812F)  # WRAP_T = CLAMP_TO_EDGE
            GLES20.glBindTexture(GL_TEXTURE_EXTERNAL_OES, 0)
        except BaseException as e:
            print("GLES20 tex params:", e)
        self.kivy_tex.flip_vertical()
        self.surface_tex = SurfaceTexture(int(self.kivy_tex.id))
        self.surface_tex.setDefaultBufferSize(1280, 720)
        self.surface = Surface(self.surface_tex)

    def _free_surface(self):
        for obj in (self.surface, self.surface_tex):
            try:
                if obj:
                    obj.release()
            except Exception:
                pass
        self.surface = None
        self.surface_tex = None

    def set_bounds(self, rect):
        """Called ~15x/s by the card: where (Android px) the native video view should sit."""
        if not self.use_native or self.nv is None:
            return
        self.last_rect = rect
        self.nv.place(rect if (rect is not None and self.running) else None)

    def _fallback_to_oes(self, gen):
        if gen != self._gen:
            return
        print("Native view unavailable -> falling back to Kivy OES path")
        self.use_native = False
        self.start(self._last_url, self._use_tcp)

    def release_surface(self):
        """Call only when the app is closing."""
        self._teardown()
        self._free_surface()

    def _teardown(self):
        """Stop everything EXCEPT the surface."""
        self._gen += 1
        self.running = False
        self.is_ready = False
        self.stop_recording()
        if self._proxy:
            self._proxy.close()
            self._proxy = None
        if self._poll_ev:
            self._poll_ev.cancel()
            self._poll_ev = None
        if self.exo:
            self._release_exo_on_ui(self.exo)
            self.exo = None
        if self.use_native and self.nv is not None:
            self.nv.hide()

    @mainthread
    def start(self, url, use_tcp=True):
        self._teardown()
        gen = self._gen
        self._frames = 0
        self._last_err = ""
        self._last_url = url
        self._use_tcp = use_tcp
        exo_url = url
        try:
            _, h_, pt_, pth_, u_, pw_ = parse_rtsp_safe(url)
            self._proxy = RtspAuthProxy(h_, pt_, u_, pw_)
            exo_url = f"rtsp://127.0.0.1:{self._proxy.start()}{pth_}"
        except Exception as e:
            print("PROXY start failed:", e)
        try:
            if self.use_native:
                if self.nv is None:
                    self.nv = NativeVideoView()
                self.nv.create()
            else:
                self._ensure_surface()
            self.running = True
            self.is_ready = False
            self._start_t = time.time()
            self._poll_ev = Clock.schedule_interval(self._update_frame, 1.0 / 30.0)
            self._start_exo_on_ui(exo_url, self.surface, use_tcp, gen)
        except BaseException as exc:
            detail = getattr(exc, "innermessage", "") or getattr(exc, "classname", "") or str(exc)
            self._on_stream_fail(f"GL:{detail[:60]}")

    @run_on_ui_thread
    def _start_exo_on_ui(self, url, surface, use_tcp, gen):
        if gen != self._gen:
            return
        try:
            from jnius import autoclass
            PythonActivity = autoclass("org.kivy.android.PythonActivity")
            ExoBuilder = autoclass("androidx.media3.exoplayer.ExoPlayer$Builder")
            RtspFactory = autoclass("androidx.media3.exoplayer.rtsp.RtspMediaSource$Factory")
            MediaItem = autoclass("androidx.media3.common.MediaItem")
            AndroidUri = autoclass("android.net.Uri")

            android_uri = AndroidUri.parse(exo_uri_string(url))
            self.on_status(f"Dial:{android_uri.getHost()}")

            ctx = PythonActivity.mActivity.getApplicationContext()
            try:
                RenderersFactory = autoclass("androidx.media3.exoplayer.DefaultRenderersFactory")
                rf = RenderersFactory(ctx)
                rf.setEnableDecoderFallback(True)
                if self._prefer_sw:
                    try:
                        self._sel = SoftFirstSelector()
                        rf.setMediaCodecSelector(self._sel)
                        print("using software-first decoder selection")
                    except BaseException as e_sel:
                        print("software selector failed:", e_sel)
                player = ExoBuilder(ctx, rf).build()
            except BaseException as e_rf:
                print("RenderersFactory fallback failed:", e_rf)
                player = ExoBuilder(ctx).build()
            self.listener = ExoPlayerEventListener(
                lambda s, g=gen: self._on_exo_state(s, g),
                lambda m, g=gen: self._on_exo_error(m, g),
                lambda w, h, g=gen: self._on_exo_size(w, h, g),
            )
            player.addListener(self.listener)
            if self.use_native:
                if self.nv is None or self.nv.view is None:
                    try:
                        player.release()
                    except Exception:
                        pass
                    Clock.schedule_once(lambda dt: self._fallback_to_oes(gen), 0)
                    return
                player.setVideoTextureView(self.nv.view)
            else:
                player.setVideoSurface(surface)
            player.setVolume(0.0 if self.muted else 1.0)

            rtsp_factory = RtspFactory()
            rtsp_factory.setForceUseRtpTcp(bool(use_tcp))
            rtsp_factory.setTimeoutMs(8000)

            media_source = rtsp_factory.createMediaSource(MediaItem.fromUri(android_uri))
            player.setMediaSource(media_source)
            player.prepare()
            player.setPlayWhenReady(True)
            if gen != self._gen:
                # replaced while we were building it
                for m in ("stop", "release"):
                    try:
                        getattr(player, m)()
                    except Exception:
                        pass
                return
            self.exo = player
        except BaseException as exc:
            detail = getattr(exc, "innermessage", "") or getattr(exc, "classname", "") or str(exc)
            if gen == self._gen:
                Clock.schedule_once(lambda dt: self._on_stream_fail(f"UI:{detail[:60]}"), 0)

    def _on_exo_state(self, state, gen):
        if gen != self._gen:
            return
        if state == 3:
            self.is_ready = True
            self.on_status("LIVE")
        elif state == 4:
            Clock.schedule_once(lambda dt: self._on_stream_fail("Stream Ended"), 0)

    def _on_exo_size(self, w, h, gen):
        if gen != self._gen:
            return
        self.vid_size = (int(w), int(h))
        if self.rec is not None:
            self.rec.w, self.rec.h = int(w), int(h)
        if self.on_size:
            Clock.schedule_once(lambda dt: self.on_size(w, h), 0)

    def _on_exo_error(self, msg, gen):
        print("EXO ERROR (gen %s/%s):" % (gen, self._gen), msg)
        if gen != self._gen:
            return  # stale player; ignore
        low = msg.lower()
        if "decoder" in low:
            self._prefer_sw = True               # next attempt: software decoder first
        network_like = ("error_code_io" in low or "timeout" in low)
        bad_login = ("401" in low or "unauthor" in low or "resolve" in low)
        if self._use_tcp and self.running and network_like and not bad_login:
            self.on_status("Retrying UDP...")
            Clock.schedule_once(lambda dt: self.start(self._last_url, use_tcp=False), 0.15)
        else:
            Clock.schedule_once(lambda dt: self._on_stream_fail(f"Err:{msg}"), 0)

    def _on_stream_fail(self, reason):
        self.stop()
        self.on_status(reason)

    def _update_frame(self, dt):
        if not self.running:
            return False
        if self.use_native:
            if not self.is_ready and (time.time() - self._start_t) > 12.0:
                self._on_stream_fail("Timeout (12s)")
                return False
            return True
        try:
            if self.is_ready and self.surface_tex is not None:
                self.surface_tex.updateTexImage()
                self._frames += 1
                self.on_texture(self.kivy_tex)
            elif not self.is_ready and (time.time() - self._start_t) > 12.0:
                self._on_stream_fail("Timeout (12s)")
                return False
        except Exception as e:
            self._last_err = str(e)[:80]
            print("update_frame:", e)
        return True

    def start_recording(self, path):
        """-> (ok, message). Video only; needs H.264/H.265 from the camera."""
        if not self._proxy or not self.running:
            return False, "Rec: start the stream first"
        vi = self._proxy.video_info
        if not vi or not vi.get("codec"):
            return False, "Rec: video type not recognised yet"
        self.stop_recording()
        w, h = self.vid_size
        self.rec = RtpVideoRecorder(vi["codec"], vi["pt"], MuxerSink(path), w, h, vi.get("sets"), self._proxy.audio_info)
        self._proxy.rec = self.rec
        ai = self._proxy.audio_info
        note = ("audio " + ai["codec"].upper()) if ai else ("NO audio (camera offers: " + self._proxy.audio_desc + ")")
        return True, "Rec: waiting for key frame - " + note

    def stop_recording(self):
        r, self.rec = self.rec, None
        if self._proxy is not None:
            self._proxy.rec = None
        if r is not None:
            r.close()
            return r
        return None

    def diag(self):
        ts = 0
        try:
            ts = int(self.surface_tex.getTimestamp()) if self.surface_tex else 0
        except Exception:
            pass
        if self.use_native:
            err = self._last_err or (self.nv.error if self.nv else "")
            return (f"native view={'ok' if (self.nv and self.nv.view is not None) else 'none'} rect={self.last_rect} "
                    f"mode={getattr(self.nv, 'mode', '?')} ui={getattr(self.nv, 'readback', None)} lat={getattr(self.nv, 'lat_ms', -1)}ms {err}")
        return f"fr={self._frames} ts={'ok' if ts > 0 else 0} {self._last_err}"

    def set_mute(self, muted):
        self.muted = muted
        self._apply_mute_on_ui(muted)

    @run_on_ui_thread
    def _apply_mute_on_ui(self, muted):
        if self.exo:
            try:
                self.exo.setVolume(0.0 if muted else 1.0)
            except Exception:
                pass

    @run_on_ui_thread
    def _release_exo_on_ui(self, player_ref):
        if player_ref:
            for m in ("stop", "release"):
                try:
                    getattr(player_ref, m)()
                except Exception:
                    pass

    @mainthread
    def stop(self):
        self._teardown()


class TwoWayAudioEngine:
    def __init__(self, on_status_change=None, on_mic_end=None):
        self.on_status_change = on_status_change
        self.on_mic_end = on_mic_end
        self.talk_diag = ""
        self.speaker_active = False
        self.mic_active = False
        self.muted = True
        self._stop_mic = threading.Event()
        self.rtsp_url = None
        self.native_player = None
        self.desktop_audio_player = None

    def _notify(self, msg):
        if self.on_status_change:
            Clock.schedule_once(lambda dt: self.on_status_change(msg), 0)

    def attach_native(self, native_player):
        self.native_player = native_player
        if self.native_player:
            self.native_player.set_mute(self.muted)

    def toggle_speaker(self, rtsp_url):
        self.rtsp_url = rtsp_url
        if self.native_player and self.native_player.running:
            self.muted = not self.muted
            self.speaker_active = not self.muted
            self.native_player.set_mute(self.muted)
            return self.speaker_active
        if FFPYPLAYER_AVAILABLE:
            if self.speaker_active:
                self.stop_speaker()
                return False
            try:
                self.desktop_audio_player = FFMediaPlayer(rtsp_url, ff_opts={"vn": True, "rtsp_transport": "tcp"})
                self.speaker_active = True
                self.muted = False
                return True
            except Exception as e:
                self._notify(f"Audio err: {str(e)[:16]}")
                return False
        self._notify("Start stream first")
        return False
    def stop_speaker(self):
        self.speaker_active = False
        self.muted = True
        if self.native_player:
            self.native_player.set_mute(True)
        if self.desktop_audio_player:
            try:
                self.desktop_audio_player.close_player()
            except Exception:
                pass
            self.desktop_audio_player = None

    def toggle_mic(self, rtsp_url):
        if platform != "android":
            self._notify("Mic Android-only")
            return False
        try:
            from android.permissions import check_permission, request_permissions, Permission
            if not check_permission(Permission.RECORD_AUDIO):
                request_permissions([Permission.RECORD_AUDIO])
                self._notify("Allow Mic & retry")
                return False
        except BaseException:
            pass
        self.rtsp_url = rtsp_url
        if self.mic_active:
            self.stop_mic()
            return False
        self._stop_mic = threading.Event()   # fresh event per session: an old loop can never be revived
        self.mic_active = True
        threading.Thread(target=self._mic_backchannel_loop, daemon=True).start()
        return True

    def stop_mic(self):
        self._stop_mic.set()
        self.mic_active = False

    def stop_all(self):
        self.stop_speaker()
        self.stop_mic()

    def _http_talk(self, host, user, pwd, stop_ev, AudioRecord, AudioFormat, AudioSource):
        """Experimental talk path used by Dahua / CP Plus firmware that has no RTSP backchannel:
        POST /cgi-bin/audio.cgi?action=postAudio with G.711 audio streamed as the body."""
        path = "/cgi-bin/audio.cgi?action=postAudio&httptype=singlepart&channel=1"
        s = rec = None

        def hdr(auth=""):
            return (f"POST {path} HTTP/1.1\r\nHost: {host}\r\nContent-Type: Audio/G.711Mu\r\n"
                    f"Content-Length: 9999999\r\nConnection: keep-alive\r\nCache-Control: no-cache\r\n{auth}\r\n").encode()
        try:
            try:
                s = socket.create_connection((host, 80), timeout=4.0)
            except Exception:
                self._notify("Talk: private protocol")
                return
            s.settimeout(3.0)
            s.sendall(hdr())
            resp = s.recv(4096).decode(errors="ignore")
            first = resp.split("\r\n")[0]
            if "401" in first:
                www = pick_www_auth(resp)
                s.close()
                s = socket.create_connection((host, 80), timeout=4.0)
                s.sendall(hdr(rtsp_auth_header("POST", path, user, pwd, www) if www else ""))
                s.settimeout(1.5)
                try:
                    resp = s.recv(4096).decode(errors="ignore")   # silence = accepted
                    first = resp.split("\r\n")[0]
                except socket.timeout:
                    first = "HTTP/1.1 200 (waiting)"
            self.talk_diag = "HTTP talk: " + first[:30]
            if " 200" not in first:
                self._notify("Talk: " + (first[9:24] or "HTTP error"))
                return
            min_buf = max(640, int(AudioRecord.getMinBufferSize(8000, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)))
            rec = AudioRecord(AudioSource.MIC, 8000, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT, min_buf)
            rec.startRecording()
            self._notify("Talking (HTTP)...")
            s.settimeout(2.0)
            pcm = bytearray(320)
            while not stop_ev.is_set():
                n = rec.read(pcm, 0, 320)
                if n > 0:
                    s.sendall(bytes(linear_to_ulaw(np.frombuffer(bytes(pcm[:n]), dtype=np.int16))))
                else:
                    time.sleep(0.01)
        except BaseException:
            if not stop_ev.is_set():
                self._notify("Talk: HTTP failed")
        finally:
            for o, m in ((rec, "stop"), (rec, "release"), (s, "close")):
                try:
                    if o:
                        getattr(o, m)()
                except BaseException:
                    pass
    def _mic_backchannel_loop(self):
        sock, rec = None, None
        stop_ev = self._stop_mic
        try:
            from jnius import autoclass
            AudioRecord = autoclass("android.media.AudioRecord")
            AudioFormat = autoclass("android.media.AudioFormat")
            AudioSource = autoclass("android.media.MediaRecorder$AudioSource")

            _, host, port, path, user, pwd = parse_rtsp_safe(self.rtsp_url)
            base_uri = f"rtsp://{host}:{port}{path or '/stream1'}"
            sock = socket.create_connection((host, port), timeout=4.0)
            sock.settimeout(3.0)
            state = {"cseq": 0, "www": ""}
            REQ = "Require: www.onvif.org/ver20/backchannel\r\n"

            def send_rtsp(method, uri, headers=""):
                text = ""
                for attempt in range(2):
                    state["cseq"] += 1
                    auth = rtsp_auth_header(method, uri, user, pwd, state["www"]) if (user and state["www"]) else ""
                    sock.sendall(f"{method} {uri} RTSP/1.0\r\nCSeq: {state['cseq']}\r\n{auth}{headers}\r\n".encode())
                    resp = b""
                    while b"\r\n\r\n" not in resp:
                        chunk = sock.recv(4096)
                        if not chunk:
                            break
                        resp += chunk
                    head, _, body = resp.decode(errors="ignore").partition("\r\n\r\n")
                    m = re.search(r"(?i)content-length:\s*(\d+)", head)
                    if m:
                        need = int(m.group(1)) - len(body)
                        while need > 0:
                            chunk = sock.recv(4096)
                            if not chunk:
                                break
                            body += chunk.decode(errors="ignore")
                            need -= len(chunk)
                    text = head + "\r\n\r\n" + body
                    if "401" in head.split("\r\n")[0] and attempt == 0 and user:
                        www = pick_www_auth(head)
                        if www:
                            state["www"] = www
                            continue
                    return text
                return text

            desc = send_rtsp("DESCRIBE", base_uri, "Accept: application/sdp\r\n" + REQ)
            if "200" not in desc.split("\r\n")[0]:
                print("TALK: DESCRIBE failed:", desc[:300])
                self._notify("Talk: " + desc.split("\r\n")[0][:18])
                return
            if "sendonly" not in desc:
                try:
                    ms = re.findall(r"(?m)^m=(\w+)", desc)
                    dirs = re.findall(r"(?m)^a=(sendonly|recvonly|sendrecv)", desc)
                    self.talk_diag = "SDP m=" + "+".join(ms) + " dir=" + ",".join(dirs)
                except BaseException:
                    self.talk_diag = "SDP ?"
                print("TALK: no backchannel in SDP:", desc[:900])
                # Fallback (experimental): Dahua/CP Plus-style HTTP audio upload on port 80
                self._notify("Talk: trying HTTP...")
                self._http_talk(host, user, pwd, stop_ev, AudioRecord, AudioFormat, AudioSource)
                return
            control = ""
            for blk in re.split(r"\r?\n(?=m=)", desc):
                if "a=sendonly" in blk:
                    c = re.search(r"a=control:(\S+)", blk)
                    if c:
                        control = c.group(1).strip()
                    break
            if control.lower().startswith("rtsp://"):
                track_uri = control
            elif control and control != "*":
                track_uri = f"{base_uri.rstrip('/')}/{control}"
            else:
                track_uri = f"{base_uri}/trackID=2"
            setup = send_rtsp("SETUP", track_uri, "Transport: RTP/AVP/TCP;unicast;interleaved=0-1\r\n" + REQ)
            if "200" not in setup.split("\r\n")[0]:
                print("TALK: SETUP failed:", setup[:300])
                self._notify("Talk N/A on cam")
                return
            sess = next((l.split(":", 1)[1].split(";")[0].strip() for l in setup.splitlines() if l.lower().startswith("session:")), "")
            mi = re.search(r"interleaved=(\d+)", setup)
            chan = int(mi.group(1)) if mi else 0
            send_rtsp("PLAY", base_uri, f"Session: {sess}\r\nRange: npt=0.000-\r\n" + REQ)

            def _drain():
                try:
                    sock.settimeout(1.0)
                    while not stop_ev.is_set():
                        try:
                            if not sock.recv(4096):
                                break
                        except socket.timeout:
                            continue
                except Exception:
                    pass
            threading.Thread(target=_drain, daemon=True).start()

            min_buf = max(640, int(AudioRecord.getMinBufferSize(8000, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT)))
            rec = AudioRecord(AudioSource.MIC, 8000, AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT, min_buf)
            rec.startRecording()
            self._notify("Talking...")
            seq, ts = 1, 0
            pcm_buf = bytearray(320)
            while not stop_ev.is_set():
                n = rec.read(pcm_buf, 0, 320)
                if n > 0:
                    payload = linear_to_ulaw(np.frombuffer(bytes(pcm_buf[:n]), dtype=np.int16))
                    pkt = struct.pack("!BBHII", 0x80, 0x00, seq & 0xFFFF, ts, 0x12345678) + payload
                    sock.sendall(struct.pack("!BBH", 0x24, chan, len(pkt)) + pkt)
                    seq, ts = seq + 1, ts + (n // 2)
                else:
                    time.sleep(0.01)
        except BaseException:
            if not stop_ev.is_set():
                self._notify("Talk N/A on cam")
        finally:
            stop_ev.set()
            if self._stop_mic is stop_ev:
                self.mic_active = False
                if self.on_mic_end:
                    Clock.schedule_once(lambda dt: self.on_mic_end(), 0)
            try:
                if rec:
                    rec.stop()
                    rec.release()
                if sock:
                    sock.close()
            except BaseException:
                pass
class OnvifPTZController:
    NS_ENV = "http://www.w3.org/2003/05/soap-envelope"
    NS_WSSE = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-secext-1.0.xsd"
    NS_WSU = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-utility-1.0.xsd"
    PW_DIGEST = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-username-token-profile-1.0#PasswordDigest"
    ENC_B64 = "http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary"
    DEVICE_PATHS = ["/onvif/device_service", "/onvif/service", "/onvif/device"]
    FALLBACK_EPS = [
        ("/onvif/media_service", "/onvif/ptz_service"),
        ("/onvif/service", "/onvif/service"),
        ("/onvif/device_service", "/onvif/device_service"),
        ("/onvif/Media", "/onvif/PTZ"),
        ("/onvif/media", "/onvif/ptz"),
    ]
    DEFAULT_PORTS = [2020, 8000, 80, 8080, 8899, 5000, 2000]

    def __init__(self):
        self.ptz_url = None
        self.profile_token = None
        self.connected = False
        self.active_port = None
        self.media_url = None
        self.opener = None
        self.user = ""
        self.pwd = ""
        self.host_key = "cam"
        self.no_timeout = False
        self.on_error = None
        self.store_path = "ptz_presets.json"
        self._q = None

    def _wsse_header(self):
        nonce_raw = os.urandom(16)
        created = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        digest = hashlib.sha1(nonce_raw + created.encode("utf-8") + self.pwd.encode("utf-8")).digest()
        nonce_b64 = base64.b64encode(nonce_raw).decode("ascii")
        digest_b64 = base64.b64encode(digest).decode("ascii")
        return (
            f'<s:Header><wsse:Security s:mustUnderstand="1" xmlns:wsse="{self.NS_WSSE}" xmlns:wsu="{self.NS_WSU}">'
            f'<wsse:UsernameToken><wsse:Username>{self.user}</wsse:Username>'
            f'<wsse:Password Type="{self.PW_DIGEST}">{digest_b64}</wsse:Password>'
            f'<wsse:Nonce EncodingType="{self.ENC_B64}">{nonce_b64}</wsse:Nonce>'
            f'<wsu:Created>{created}</wsu:Created></wsse:UsernameToken></wsse:Security></s:Header>'
        )

    def _soap_post(self, url, body_xml):
        envelope = (
            '<?xml version="1.0" encoding="utf-8"?>'
            f'<s:Envelope xmlns:s="{self.NS_ENV}" '
            'xmlns:tds="http://www.onvif.org/ver10/device/wsdl" '
            'xmlns:trt="http://www.onvif.org/ver10/media/wsdl" '
            'xmlns:tptz="http://www.onvif.org/ver20/ptz/wsdl" '
            'xmlns:tt="http://www.onvif.org/ver10/schema">'
            f'{self._wsse_header()}<s:Body>{body_xml}</s:Body></s:Envelope>'
        ).encode("utf-8")
        req = Request(url, data=envelope, headers={"Content-Type": "application/soap+xml; charset=utf-8"})
        with self.opener.open(req, timeout=3.0) as resp:
            return resp.read().decode("utf-8", errors="ignore")

    def _probe_rtsp_describe(self, host, port, user, pwd, path):
        return rtsp_describe_ok(host, port, path, user, pwd)

    def _open_port(self, host, port):
        try:
            with socket.create_connection((host, int(port)), timeout=0.7):
                pass
        except Exception:
            return False
        base = f"http://{host}:{port}"
        mgr = HTTPPasswordMgrWithDefaultRealm()
        mgr.add_password(None, base, self.user, self.pwd)
        self.opener = build_opener(HTTPBasicAuthHandler(mgr), HTTPDigestAuthHandler(mgr))
        return True

    def _find_services(self, host, port):
        """Returns (media_url, ptz_url, profile_token) or None."""
        base = f"http://{host}:{port}"
        pairs = []
        for dp_ in self.DEVICE_PATHS:
            try:
                xml = self._soap_post(base + dp_, "<tds:GetCapabilities><tds:Category>All</tds:Category></tds:GetCapabilities>")
            except Exception:
                continue
            mm = re.search(r"<(?:\w+:)?Media>\s*<(?:\w+:)?XAddr>([^<]+)<", xml)
            pm = re.search(r"<(?:\w+:)?PTZ>\s*<(?:\w+:)?XAddr>([^<]+)<", xml)
            if mm:
                m_path = urlparse(mm.group(1).strip()).path
                p_path = urlparse(pm.group(1).strip()).path if pm else m_path
                pairs.append((m_path, p_path))
                break
        pairs += self.FALLBACK_EPS
        for m_ep, p_ep in pairs:
            try:
                xml = self._soap_post(base + m_ep, "<trt:GetProfiles/>")
                m = re.search(r'<[^>]*Profiles[^>]*token=["\']([^"\']+)["\']', xml)
                if m:
                    return base + m_ep, base + p_ep, m.group(1)
            except Exception:
                continue
        return None

    def auto_discover_camera(self, host, user, pwd, rtsp_port="554"):
        self.user, self.pwd = user, pwd
        self.last_rtsp_port = ""
        for port in self.DEFAULT_PORTS:
            if not self._open_port(host, port):
                continue
            found = self._find_services(host, port)
            if not found:
                continue
            self.media_url, self.ptz_url, self.profile_token = found
            self.connected = True
            self.active_port = port
            try:
                uri_body = (
                    "<trt:GetStreamUri><trt:StreamSetup><tt:Stream>RTP-Unicast</tt:Stream>"
                    "<tt:Transport><tt:Protocol>RTSP</tt:Protocol></tt:Transport></trt:StreamSetup>"
                    f"<trt:ProfileToken>{self.profile_token}</trt:ProfileToken></trt:GetStreamUri>"
                )
                u_xml = self._soap_post(self.media_url, uri_body)
                um = re.search(r'<[^>]*Uri[^>]*>([^<]+)</[^>]*Uri>', u_xml)
                if um:
                    _, _, r_prt, r_pth, _, _ = parse_rtsp_safe(um.group(1).strip().replace("&amp;", "&"))
                    if rtsp_alive(host, r_prt):
                        self.last_rtsp_port = str(r_prt)      # the camera told us its real video port
                    return True, r_pth, str(port)
            except Exception:
                pass
            return False, "", str(port)
        for cand in COMMON_RTSP_PATHS:
            if self._probe_rtsp_describe(host, rtsp_port, user, pwd, cand):
                return True, cand, ""
        return False, "", ""

    def connect(self, rtsp_url, custom_port=None):
        _, host, _, _, self.user, self.pwd = parse_rtsp_safe(rtsp_url)
        self.host_key = host or "cam"
        if not host or not self.user:
            return False, "Need user/pass"
        ports = [int(custom_port)] if str(custom_port).isdigit() else []
        ports += [p for p in self.DEFAULT_PORTS if p not in ports]
        for port in ports:
            if not self._open_port(host, port):
                continue
            found = self._find_services(host, port)
            if found:
                self.media_url, self.ptz_url, self.profile_token = found
                self.connected = True
                self.active_port = port
                return True, f"PTZ Ready (:{port})"
        return False, "PTZ Port Not Found"

    # ---- command queue: one worker, strictly ordered, so a late "move" can never overtake a "stop"
    def _ensure_worker(self):
        if getattr(self, "_q", None) is None:
            self._q = queue.Queue()
            threading.Thread(target=self._worker, daemon=True).start()

    def _worker(self):
        while True:
            body = self._q.get()
            try:
                self._soap_post(self.ptz_url, body)
            except Exception as e:
                print("PTZ cmd error:", e)
                if "<tptz:Timeout>" in body:
                    # some cameras reject the optional Timeout element: remember and retry without it
                    self.no_timeout = True
                    try:
                        self._soap_post(self.ptz_url, re.sub(r"<tptz:Timeout>.*?</tptz:Timeout>", "", body))
                        continue
                    except Exception as e2:
                        e = e2
                if self.on_error:
                    try:
                        self.on_error(str(e))
                    except Exception:
                        pass

    def _submit(self, body, drop_pending=False):
        self._ensure_worker()
        if drop_pending:
            try:
                while True:
                    self._q.get_nowait()
            except queue.Empty:
                pass
        self._q.put(body)

    def move(self, pan=0.0, tilt=0.0, zoom=0.0):
        if not self.connected:
            return
        # Timeout PT1S: the camera stops by itself if our "stop" is ever lost
        self._submit(f'<tptz:ContinuousMove><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                     f'<tptz:Velocity><tt:PanTilt x="{pan:.3f}" y="{tilt:.3f}"/><tt:Zoom x="{zoom:.3f}"/></tptz:Velocity>'
                     + ('' if self.no_timeout else '<tptz:Timeout>PT1S</tptz:Timeout>') + '</tptz:ContinuousMove>')

    def stop(self):
        if not self.connected:
            return
        self._submit(f'<tptz:Stop><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                     '<tptz:PanTilt>true</tptz:PanTilt><tptz:Zoom>true</tptz:Zoom></tptz:Stop>', drop_pending=True)

    # ---- presets ("View 1..4")
    def _tokens(self):
        try:
            with open(self.store_path) as fh:
                return json.load(fh).get(self.host_key, {})
        except Exception:
            return {}

    def _save_token(self, slot, tok):
        try:
            data = {}
            if os.path.exists(self.store_path):
                with open(self.store_path) as fh:
                    data = json.load(fh)
            data.setdefault(self.host_key, {})[str(slot)] = tok
            with open(self.store_path, "w") as fh:
                json.dump(data, fh)
        except Exception as e:
            print("preset store:", e)

    def _tokens_named(self, slot):
        """All preset tokens on the camera that are called 'View N' (oldest first)."""
        out = []
        try:
            xml = self._soap_post(self.ptz_url,
                f'<tptz:GetPresets><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken></tptz:GetPresets>')
            for m in re.finditer(r"<(?:\w+:)?Preset\b[^>]*token=\"([^\"]+)\"[^>]*>(.*?)</(?:\w+:)?Preset>", xml, re.S):
                nm = re.search(r"<(?:\w+:)?Name>([^<]*)<", m.group(2))
                if nm and nm.group(1).strip().lower() == f"view {slot}":
                    out.append(m.group(1))
        except Exception as e:
            print("GetPresets:", e)
        return out

    def _token_by_name(self, slot):
        t = self._tokens_named(slot)
        return t[-1] if t else ""

    def _remove_preset(self, tok):
        try:
            self._soap_post(self.ptz_url,
                f'<tptz:RemovePreset><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                f'<tptz:PresetToken>{tok}</tptz:PresetToken></tptz:RemovePreset>')
        except Exception as e:
            print("RemovePreset:", e)

    def test_goto(self, slot, variant):
        """Experiment for cameras that ignore GotoPreset: try different command forms and show the raw answer."""
        tok = self._tokens().get(str(slot), "")
        if variant == "home":
            body = f'<tptz:GotoHomePosition><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken></tptz:GotoHomePosition>'
        elif not tok:
            return f"View {slot} has no saved token - hold the View button first."
        elif variant == "nospeed":
            body = (f'<tptz:GotoPreset><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                    f'<tptz:PresetToken>{tok}</tptz:PresetToken></tptz:GotoPreset>')
        else:
            body = (f'<tptz:GotoPreset><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                    f'<tptz:PresetToken>{tok}</tptz:PresetToken>'
                    '<tptz:Speed><tt:PanTilt x="0.5" y="0.5"/><tt:Zoom x="0.5"/></tptz:Speed></tptz:GotoPreset>')
        try:
            xml = self._soap_post(self.ptz_url, body)
            x = re.sub(r"\s+", " ", xml or "")
            m = re.search(r"<(?:\w+:)?Body[^>]*>(.*)</(?:\w+:)?Body>", x)
            x = re.sub(r'\sxmlns(:\w+)?="[^"]*"', "", m.group(1) if m else x)
            return f"{variant} (token {tok or '-'}) -> " + (x[:300] or "empty answer (= accepted)")
        except Exception as e:
            return f"{variant} failed: {str(e)[:120]}"

    def diagnose(self):
        """Plain-text report of what the camera answers to the ONVIF position/preset questions."""
        out = [f"connected: {self.connected}", f"ptz url: {self.ptz_url}", f"profile: {self.profile_token}"]
        if not self.connected:
            return "\n".join(out + ["PTZ is not connected. Open PTZ on the camera tile first."])
        def clip(x):
            x = re.sub(r"\s+", " ", x or "")
            m = re.search(r"<(?:\w+:)?Body[^>]*>(.*)</(?:\w+:)?Body>", x)
            x = m.group(1) if m else x
            x = re.sub(r'\sxmlns(:\w+)?="[^"]*"', "", x)
            return x[:600]
        try:
            out.append("GetStatus -> " + clip(self._soap_post(self.ptz_url,
                f'<tptz:GetStatus><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken></tptz:GetStatus>')))
        except Exception as e:
            out.append("GetStatus failed: " + str(e)[:80])
        try:
            out.append("GetPresets -> " + clip(self._soap_post(self.ptz_url,
                f'<tptz:GetPresets><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken></tptz:GetPresets>')))
        except Exception as e:
            out.append("GetPresets failed: " + str(e)[:80])
        out.append("last preset reply -> " + clip(getattr(self, "last_reply", "")))
        out.append("saved: " + clip(json.dumps(self._tokens())))
        return "\n".join(out)

    def _get_pos(self):
        """Current (pan, tilt, zoom) from GetStatus, or None if the camera does not report it."""
        try:
            xml = self._soap_post(self.ptz_url,
                f'<tptz:GetStatus><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken></tptz:GetStatus>')
            pt = re.search(r"<(?:\w+:)?PanTilt\s+x=\"([-\d.eE]+)\"\s+y=\"([-\d.eE]+)\"", xml)
            zm = re.search(r"<(?:\w+:)?Zoom\s+x=\"([-\d.eE]+)\"", xml)
            if not pt:
                return None
            pos = [float(pt.group(1)), float(pt.group(2)), float(zm.group(1)) if zm else 0.0]
            if pos == [0.0, 0.0, 0.0]:
                return None            # many cameras always answer 0,0,0 = they do not report a position
            return pos
        except Exception:
            return None

    def _save_pos(self, slot, pos):
        try:
            data = {}
            if os.path.exists(self.store_path):
                with open(self.store_path) as fh:
                    data = json.load(fh)
            data.setdefault(self.host_key, {})["pos" + str(slot)] = pos
            with open(self.store_path, "w") as fh:
                json.dump(data, fh)
        except Exception as e:
            print("pos store:", e)

    def _absolute_move(self, pos):
        self._soap_post(self.ptz_url,
            f'<tptz:AbsoluteMove><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
            f'<tptz:Position><tt:PanTilt x="{pos[0]:.4f}" y="{pos[1]:.4f}"/><tt:Zoom x="{pos[2]:.4f}"/></tptz:Position>'
            '<tptz:Speed><tt:PanTilt x="1" y="1"/><tt:Zoom x="1"/></tptz:Speed></tptz:AbsoluteMove>')

    @staticmethod
    def _far(a, b):
        return max(abs(a[0] - b[0]), abs(a[1] - b[1]), abs(a[2] - b[2])) > 0.04

    def _set_verdict(self, v):
        try:
            data = {}
            if os.path.exists(self.store_path):
                with open(self.store_path) as fh:
                    data = json.load(fh)
            data.setdefault(self.host_key, {})["verdict"] = v
            with open(self.store_path, "w") as fh:
                json.dump(data, fh)
        except Exception as e:
            print("verdict store:", e)

    def verdict(self):
        try:
            return self._tokens().get("verdict", "")
        except Exception:
            return ""

    def verdict_text(self):
        return {
            "works": "Views WORK on this camera: it reports its position and went to the saved view.",
            "unverified": "The camera ACCEPTS view commands but does not report where it points, so the app cannot confirm "
                          "that it moves. Test it yourself with the steps below.",
            "unsupported": "This camera does NOT support views (it refused the command or did not move).",
        }.get(self.verdict(), "Not tested yet. In the Feed open PTZ, hold a View button to save one, then tap it.")

    def set_preset(self, slot):
        if not self.connected:
            return False, "Open PTZ first"
        for t in self._tokens_named(slot):          # clear earlier 'View N' entries so the newest one is unambiguous
            self._remove_preset(t)
        tok, note = "", ""
        try:
            xml = self._soap_post(self.ptz_url,
                f'<tptz:SetPreset><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                f'<tptz:PresetName>View {slot}</tptz:PresetName></tptz:SetPreset>')
            self.last_reply = xml[:300]
            if re.search(r"<(?:\w+:)?Fault", xml):
                note = "camera refused ONVIF preset"
                self._set_verdict("unsupported")
            else:
                m = re.search(r"<(?:\w+:)?PresetToken>([^<]+)<", xml)
                tok = m.group(1) if m else self._token_by_name(slot)
        except Exception as e:
            note = str(e)[:24]
        pos = self._get_pos()
        if tok:
            self._save_token(slot, tok)
        if pos:
            self._save_pos(slot, pos)
        if tok or pos:
            if tok and not pos and self.verdict() != "works":
                self._set_verdict("unverified")
                return True, f"View {slot} saved (camera can't confirm positions - see PTZ test)"
            return True, f"View {slot} saved" + ("" if tok else " (pos)")
        return False, f"View {slot}: camera cannot save positions ({note or 'no reply'})"

    def goto_preset(self, slot):
        if not self.connected:
            return False, "Open PTZ first"
        store = self._tokens()
        tok = store.get(str(slot), "")
        pos = store.get("pos" + str(slot))
        if not tok and not pos:
            return False, f"View {slot} empty - hold to save"
        try:
            before = self._get_pos() if (tok and pos) else None
            if tok:
                try:
                    xml = self._soap_post(self.ptz_url,
                        f'<tptz:GotoPreset><tptz:ProfileToken>{self.profile_token}</tptz:ProfileToken>'
                        f'<tptz:PresetToken>{tok}</tptz:PresetToken>'
                        '<tptz:Speed><tt:PanTilt x="1" y="1"/><tt:Zoom x="1"/></tptz:Speed></tptz:GotoPreset>')
                    self.last_reply = xml[:300]
                    if re.search(r"<(?:\w+:)?Fault", xml):
                        self._set_verdict("unsupported")
                        return False, f"View {slot}: this camera refused the command (views not supported)"
                except Exception as e:
                    self.last_reply = str(e)[:200]
            if not pos:
                if self.verdict() != "works":
                    self._set_verdict("unverified")
                    return True, f"Going to View {slot} (sent - can't confirm it moved)"
                return True, f"Going to View {slot}"
            time.sleep(2.5 if tok else 0.1)
            cur = self._get_pos()
            if cur is not None and not self._far(cur, pos):
                self._set_verdict("works")
                return True, f"Going to View {slot}"
            if cur is None:
                if self.verdict() != "works":
                    self._set_verdict("unverified")
                    return True, f"Going to View {slot} (sent - can't confirm it moved)"
                return True, f"Going to View {slot}"
            if tok and before is not None and self._far(cur, before):
                self._set_verdict("works")
                return True, f"Going to View {slot}"      # the camera is moving by itself - trust it
            # camera ignored the preset -> move to the saved position directly
            self._absolute_move(pos)
            time.sleep(1.8)
            cur = self._get_pos()
            if cur is not None and self._far(cur, pos):
                self._set_verdict("unsupported")
                return False, f"View {slot}: this camera did not move to the saved position"
            self._set_verdict("works")
            return True, f"Going to View {slot}"
        except Exception as e:
            return False, f"View {slot} failed: {str(e)[:60]}"


class PillSpinner(Spinner, Button):
    """Drop-down selector that looks like the pill buttons."""


class PillInput(TextInput):
    """Rounded 'pill' text box that follows the dark/light theme."""
    def __init__(self, **kw):
        kw["background_normal"] = ""
        kw["background_active"] = ""
        kw["background_disabled_normal"] = ""
        kw["background_color"] = (0, 0, 0, 0)
        kw["padding"] = [dp(16), dp(10), dp(16), dp(8)]
        kw["foreground_color"] = (1, 1, 1, 1)
        kw["cursor_color"] = (1, 1, 1, 1)
        super().__init__(**kw)
        # Pill is drawn after Kivy's own background (appended).  Kivy's cursor and text-colour instructions live
        # earlier in canvas.before, so we redraw the cursor on top of the pill and then restore the text colour
        # (otherwise the last Color here - the outline - would tint the typed text blue).
        wt = _white_tex()
        with self.canvas.before:
            self._fill = Color(0.15, 0.18, 0.23, 1)
            self._rr = RoundedRectangle(pos=self.pos, size=self.size, radius=[dp(20)], texture=wt)
            self._edge = Color(0.30, 0.38, 0.50, 1)
            self._ln = Line(rounded_rectangle=(self.x, self.y, self.width, self.height, dp(20)), width=dp(1), texture=wt)
            self._ccol = Color(0, 0, 0, 0)
            self._crect = Rectangle(pos=(0, 0), size=(1, 1), texture=wt)
            self._txt = Color(1, 1, 1, 1)
        self.dark = True
        _ALL_INPUTS.add(self)
        self.bind(pos=self._upd, size=self._upd, focus=self._upd, text=self._upd, disabled=self._upd,
                  cursor=self._upd, _cursor_blink=self._upd, _cursor_visual_pos=self._upd,
                  foreground_color=self._upd, hint_text_color=self._upd)
        self.set_theme(True)
        Clock.schedule_once(lambda dt: self.set_theme(self.dark), 0)

    def _upd(self, *a):
        r = dp(4) if BUTTON_SHAPE[0] == "box" else min(self.height / 2.0, dp(22))
        self._rr.pos, self._rr.size, self._rr.radius = self.pos, self.size, [r]
        self._ln.rounded_rectangle = (self.x, self.y, self.width, self.height, r)
        if is_colorful():
            self._edge.rgba = (0.93, 0.55, 0.13, 1) if self.focus else (0.62, 0.48, 0.90, 1)
        else:
            self._edge.rgba = (0.25, 0.55, 0.90, 1) if self.focus else ((0.30, 0.38, 0.50, 1) if self.dark else (0.70, 0.74, 0.80, 1))
        want = (1, 1, 1, 1) if self.dark else (0.05, 0.07, 0.10, 1)
        if tuple(self.foreground_color) != want:
            self.foreground_color = want          # keep typed text readable (white on dark, black on light)
        # cursor (same rule as Kivy's own)
        try:
            cx, cy = self._cursor_visual_pos
            vis = (self.focus and not self._cursor_blink
                   and int(self.x + self.padding[0]) <= cx <= int(self.x + self.width - self.padding[2]))
            self._ccol.rgba = tuple(self.cursor_color) if vis else (0, 0, 0, 0)
            self._crect.pos = (cx, cy)
            self._crect.size = (self.cursor_width, -self._cursor_visual_height)
        except Exception:
            pass
        # restore the text colour that Kivy's own rule would have set
        self._txt.rgba = (self.disabled_foreground_color if self.disabled
                          else (self.hint_text_color if not self.text else self.foreground_color))

    def set_theme(self, dark):
        self.dark = dark
        if dark:
            self._fill.rgba = (0.22, 0.17, 0.38, 1) if is_colorful() else (0.15, 0.18, 0.23, 1)
            self.foreground_color = (1, 1, 1, 1)
            self.disabled_foreground_color = (1, 1, 1, 0.5)
            self.hint_text_color = (0.55, 0.60, 0.68, 1)
            self.cursor_color = (1, 1, 1, 1)
        else:
            self._fill.rgba = (1, 1, 1, 1)
            self.foreground_color = (0.05, 0.07, 0.10, 1)
            self.disabled_foreground_color = (0.05, 0.07, 0.10, 0.5)
            self.hint_text_color = (0.50, 0.54, 0.60, 1)
            self.cursor_color = (0.05, 0.07, 0.10, 1)
        self._upd()


def theme_popup(pop):
    """Make a Popup follow the current theme (called right after creating it)."""
    try:
        app = App.get_running_app()
        if app.settings.get("theme") == "light":
            pop.background = ""
            pop.background_color = (1, 1, 1, 1)
            pop.title_color = (0.08, 0.10, 0.14, 1)
            pop.separator_color = (0.25, 0.55, 0.90, 1)
            app.theme_widget(pop.content, False)
    except Exception as exc:
        print("theme_popup:", exc)


class GearButton(Button):
    """Gear icon drawn with canvas lines (no font needed)."""
    def __init__(self, **kw):
        kw["background_color"] = (0, 0, 0, 0)
        kw["background_normal"] = ""
        kw["background_down"] = ""
        super().__init__(text="", **kw)
        self._trig = Clock.create_trigger(self._draw, -1)
        self.bind(pos=self._trig, size=self._trig)
        self._trig()

    def _draw(self, *a):
        import math
        self.canvas.after.clear()
        cx, cy = self.center_x, self.center_y
        r = min(self.width, self.height) * 0.17
        with self.canvas.after:
            Color(0.62, 0.68, 0.76, 1)
            Line(circle=(cx, cy, r), width=dp(1.1))
            Line(circle=(cx, cy, r * 0.4), width=dp(1.0))
            for k in range(8):
                ang = k * math.pi / 4
                Line(points=[cx + math.cos(ang) * r, cy + math.sin(ang) * r,
                             cx + math.cos(ang) * r * 1.45, cy + math.sin(ang) * r * 1.45], width=dp(1.6))


def external_storage_dir():
    """App-writable folder on an SD card / USB-OTG drive, or None."""
    if platform != "android":
        return None
    try:
        from jnius import autoclass
        PA = autoclass("org.kivy.android.PythonActivity")
        dirs = PA.mActivity.getExternalFilesDirs(None)
        for i in range(1, len(dirs)):
            d = dirs[i]
            if d is not None:
                p = d.getAbsolutePath()
                os.makedirs(p, exist_ok=True)
                return p
    except BaseException as exc:
        print("external storage:", exc)
    return None


class SettingsScreen(Screen):
    """Per-camera settings: a menu of topics; 'Recording' opens its own page."""
    PLANNED = {
        "Night / IR mode": "Switching IR / night vision is a private feature of each brand (not ONVIF). Not available yet.",
        "Camera light": "The camera light is a private feature of each brand. Not available yet.",
        "Motion tracking": "Motion tracking on/off is a private feature of each brand. Not available yet.",
        "Automations": "Automations (morning/night mode) run inside the camera maker's cloud. Not available yet.",
    }

    def __init__(self, app_ref, **kwargs):
        super().__init__(name="settings", **kwargs)
        self.app_ref = app_ref
        self.tile = None
        self.page = "menu"
        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        self.hdr_lbl = Label(text="[b]Settings[/b]", markup=True, font_size="16sp", size_hint_y=None, height=dp(42))
        root.add_widget(self.hdr_lbl)
        self.body = BoxLayout(orientation="vertical", spacing=dp(8))
        root.add_widget(self.body)
        bar = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
        back_b = Button(text="< Back", background_color=(0.28, 0.31, 0.36, 1), font_size="13sp")
        back_b.bind(on_release=lambda x: self._back())
        bar.add_widget(back_b)
        root.add_widget(bar)
        self.add_widget(root)

    # ---- helpers
    def _row_btn(self, text, cb, color=(0.17, 0.21, 0.27, 1)):
        b = Button(text=text, size_hint_y=None, height=dp(52), font_size="13sp", halign="left", valign="middle", background_color=color)
        b.bind(size=lambda i, v: setattr(i, "text_size", (v[0] - dp(36), v[1])))
        b.padding = (dp(18), 0)
        b.bind(on_release=lambda x: cb())
        return b

    def _label(self, text, h=None, size="11sp", color=(0.7, 0.74, 0.8, 1)):
        l = Label(text=text, markup=True, font_size=size, size_hint_y=None, halign="left", color=color)
        l.bind(width=lambda i, w: setattr(i, "text_size", (w, None)))
        l.bind(texture_size=lambda i, ts: setattr(i, "height", max(ts[1] + dp(6), h or 0)))
        return l

    def load_tile(self, tile):
        self.tile = tile
        self.page = "menu"
        self._show()

    def _back(self):
        if self.page != "menu":
            self.page = "menu"
            self._show()
        else:
            self.app_ref.go_home()

    def _show(self):
        self.body.clear_widgets()
        name = self.tile.cam_name if self.tile else ""
        if self.page == "menu":
            self.hdr_lbl.text = f"[b]Settings - {name}[/b]"
            self.note = self._label("")
            sc = ScrollView()
            box = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8))
            box.bind(minimum_height=box.setter("height"))
            box.add_widget(self._row_btn("Recording     >", lambda: self._open("rec")))
            box.add_widget(self._row_btn("PTZ / views test     >", lambda: self._open("ptz")))
            for k, msg in self.PLANNED.items():
                b = self._row_btn(k + "     (not available yet)", lambda m=msg: setattr(self.note, "text", m))
                b.color = (0.62, 0.66, 0.72, 1)
                box.add_widget(b)
            sc.add_widget(box)
            self.body.add_widget(sc)
            self.body.add_widget(self.note)
        elif self.page == "ptz":
            self.hdr_lbl.text = f"[b]PTZ / views test - {name}[/b]"
            self.diag_out = self._label("Tap 'Run test' and send me a screenshot of the result.", size="11sp", color=(1, 1, 1, 1))
            self.body.add_widget(self._label("[b]Views on this camera:[/b] " + self.tile.ptz.verdict_text() +
                "\n\n[b]Check it yourself:[/b] 1) In the Feed open PTZ and aim at spot A. 2) Hold View 1 until it says saved. "
                "3) Aim at spot B. 4) Tap View 1 - the camera should swing back to A. If it does not, the camera does not "
                "support views. A camera that supports views needs no steps - it just works.", size="11sp"))
            sc = ScrollView()
            sc.add_widget(self.diag_out)
            run = Button(text="Run test", size_hint_y=None, height=dp(46), background_color=(0.12, 0.55, 0.32, 1))
            run.bind(on_release=lambda x: self._run_diag())
            self.body.add_widget(run)
            row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
            for lbl, var in (("Go View 1 (slow)", "speed"), ("Go View 1 (plain)", "nospeed"), ("Go Home", "home")):
                b = Button(text=lbl, font_size="11sp")
                b.bind(on_release=lambda x, v=var: self._run_goto(v))
                row.add_widget(b)
            self.body.add_widget(row)
            self.body.add_widget(sc)
        else:
            self.hdr_lbl.text = f"[b]Recording - {name}[/b]"
            cfg = self.app_ref.cam_cfg(self.tile.cam_number)
            sc = ScrollView()
            box = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8))
            box.bind(minimum_height=box.setter("height"))
            box.add_widget(self._label("[b]Where to save[/b]", h=dp(28), size="13sp", color=(1, 1, 1, 1)))
            row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
            self.loc_btns = {}
            for key, lbl in (("gallery", "Gallery"), ("app", "App folder"), ("external", "SD / USB")):
                b = Button(text=lbl, font_size="12sp")
                b._noskin = True
                b.bind(on_release=lambda x, k=key: self._set("rec_location", k))
                self.loc_btns[key] = b
                row.add_widget(b)
            box.add_widget(row)
            self.loc_note = self._label("")
            box.add_widget(self.loc_note)
            box.add_widget(self._label("[b]Overwrite / delete recordings older than[/b]", h=dp(28), size="13sp", color=(1, 1, 1, 1)))
            row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
            self.keep_btns = {}
            for days, lbl in ((0, "Never"), (7, "7 days"), (30, "30 days"), (60, "60 days")):
                b = Button(text=lbl, font_size="12sp")
                b._noskin = True
                b.bind(on_release=lambda x, d=days: self._set("keep_days", d))
                self.keep_btns[days] = b
                row.add_widget(b)
            box.add_widget(row)
            row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
            self.keep_in = PillInput(hint_text="Custom days, e.g. 45", input_filter="int", multiline=False,
                                     font_size="13sp", padding=[dp(8), dp(9)])
            row.add_widget(self.keep_in)
            set_b = Button(text="Set days", size_hint_x=0.3, font_size="12sp", background_color=(0.12, 0.55, 0.32, 1))
            set_b.bind(on_release=lambda x: self._set_custom_days())
            row.add_widget(set_b)
            box.add_widget(row)
            self.keep_note = self._label("")
            box.add_widget(self.keep_note)
            box.add_widget(self._label("Older videos of this camera (CamN_....mp4) are deleted automatically so the storage never fills up. "
                                       "'Never' keeps everything."))
            sc.add_widget(box)
            self.body.add_widget(sc)
            self._refresh()

    def _run_goto(self, variant):
        from kivy.utils import escape_markup as esc
        self.diag_out.text = "Sending... watch the camera"
        tile = self.tile
        def _t():
            txt = tile.ptz.test_goto(1, variant)
            Clock.schedule_once(lambda dt: setattr(self.diag_out, "text", esc(txt)), 0)
        threading.Thread(target=_t, daemon=True).start()

    def _run_diag(self):
        from kivy.utils import escape_markup as esc
        self.diag_out.text = "Testing..."
        tile = self.tile
        def _t():
            txt = tile.ptz.diagnose()
            Clock.schedule_once(lambda dt: setattr(self.diag_out, "text", esc(txt)), 0)
        threading.Thread(target=_t, daemon=True).start()

    def _open(self, page):
        self.page = page
        self._show()

    def _set(self, key, val):
        self.app_ref.cam_cfg(self.tile.cam_number)[key] = val
        self.app_ref.save_settings()
        self._refresh()
        if key == "keep_days":
            threading.Thread(target=self.app_ref.cleanup_old_recordings, args=(self.tile.cam_number,), daemon=True).start()

    def _set_custom_days(self):
        try:
            d = int((self.keep_in.text or "").strip())
        except Exception:
            self.keep_note.text = "Type a whole number of days first."
            return
        d = max(1, min(d, 3650))
        self.keep_in.text = ""
        self._set("keep_days", d)

    def _refresh(self):
        cfg = self.app_ref.cam_cfg(self.tile.cam_number)
        kd = cfg.get("keep_days", 0)
        self.keep_note.text = ("Now: keep %d days, then the oldest videos are deleted." % kd) if kd else "Now: never delete."
        for k, b in self.loc_btns.items():
            b.background_color = (0.12, 0.55, 0.32, 1) if cfg["rec_location"] == k else (0.22, 0.25, 0.30, 1)
        for d, b in self.keep_btns.items():
            b.background_color = (0.12, 0.55, 0.32, 1) if cfg["keep_days"] == d else (0.22, 0.25, 0.30, 1)
        ext = external_storage_dir()
        self.loc_note.text = {
            "gallery": "Videos go to Movies, so they show up in your Gallery.",
            "app": "Videos stay inside the app's own folder (not shown in Gallery).",
            "external": ("Videos go to: " + ext) if ext else "No SD card / USB drive found - plug it in. Until then Gallery is used.",
        }[cfg["rec_location"]]


class AppSettingsScreen(Screen):
    """Whole-app settings: a menu of rows, each opening its own page (like each camera's Settings)."""
    def __init__(self, app_ref, **kwargs):
        super().__init__(name="appsettings", **kwargs)
        self.app_ref = app_ref
        self.page = "menu"
        self.style_btns, self.shape_btns, self.theme_btns = {}, {}, {}
        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        self.hdr_lbl = Label(text="[b]App settings[/b]", markup=True, font_size="16sp", size_hint_y=None, height=dp(42))
        root.add_widget(self.hdr_lbl)
        self.body = BoxLayout(orientation="vertical", spacing=dp(8))
        root.add_widget(self.body)
        bar = BoxLayout(size_hint_y=None, height=dp(46))
        back_b = Button(text="< Back", background_color=(0.28, 0.31, 0.36, 1), font_size="13sp")
        back_b.bind(on_release=lambda x: self._back())
        bar.add_widget(back_b)
        root.add_widget(bar)
        self.add_widget(root)

    # ---- helpers
    def _row_btn(self, text, cb, color=(0.17, 0.21, 0.27, 1)):
        b = Button(text=text, size_hint_y=None, height=dp(52), font_size="13sp", halign="left", valign="middle", background_color=color)
        b.bind(size=lambda i, v: setattr(i, "text_size", (v[0] - dp(36), v[1])))
        b.padding = (dp(18), 0)
        b.bind(on_release=lambda x: cb())
        return b

    def _label(self, text, size="11sp", color=(0.7, 0.74, 0.8, 1)):
        l = Label(text=text, markup=True, font_size=size, size_hint_y=None, halign="left", color=color)
        l.bind(width=lambda i, w: setattr(i, "text_size", (w, None)))
        l.bind(texture_size=lambda i, ts: setattr(i, "height", ts[1] + dp(6)))
        return l

    def _choice_row(self, items, store, key):
        row = BoxLayout(size_hint_y=None, height=dp(52), spacing=dp(6))
        for val, lbl in items:
            b = Button(text=lbl, font_size="13sp")
            b._noskin = True                 # selected / not selected must stay easy to tell apart
            b.bind(on_release=lambda x, v=val: self._set(key, v))
            store[val] = b
            row.add_widget(b)
        return row

    def _scroll(self):
        sc = ScrollView()
        box = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8))
        box.bind(minimum_height=box.setter("height"))
        sc.add_widget(box)
        return sc, box

    def _back(self):
        if self.page != "menu":
            self.page = "menu"
            self._show()
        else:
            self.app_ref.go_home()

    def _open(self, page):
        self.page = page
        self._show()

    def refresh(self):
        self.page = "menu"
        self._show()

    def _show(self):
        st = self.app_ref.settings
        self.body.clear_widgets()
        self.style_btns, self.shape_btns, self.theme_btns = {}, {}, {}
        sc, box = self._scroll()
        if self.page == "menu":
            self.hdr_lbl.text = "[b]App settings[/b]"
            sty = {"detailed": "Detailed", "clean": "Clean", "super": "Super clean"}.get(st.get("style"), "Detailed")
            shp = {"box": "Box buttons", "pill": "Pill shape", "colorful": "Colorful"}.get(st.get("shape", "pill"), "Pill shape")
            app_ = "Light" if st.get("theme") == "light" else "Dark"
            box.add_widget(self._row_btn("Window style:  %s     >" % sty, lambda: self._open("style")))
            box.add_widget(self._row_btn("Themes:  %s     >" % shp, lambda: self._open("themes")))
            box.add_widget(self._row_btn("Appearance:  %s mode     >" % app_, lambda: self._open("appearance")))
            n = len(ERROR_LOG)
            box.add_widget(self._row_btn("Need Help  (%d saved message%s)     >" % (n, "" if n == 1 else "s"), lambda: self._open("help")))
            box.add_widget(Label(text="Build No. %d" % BUILD_NO, font_size="13sp", size_hint_y=None, height=dp(44),
                                 color=(0.6, 0.65, 0.72, 1)))
        elif self.page == "style":
            self.hdr_lbl.text = "[b]Window style[/b]"
            box.add_widget(self._choice_row((("detailed", "1. Detailed"), ("clean", "2. Clean"), ("super", "3. Super clean")),
                                            self.style_btns, "style"))
            box.add_widget(self._label(
                "Detailed: every camera in its own framed card with name, status and Setup/Settings buttons.\n\n"
                "Clean: just the picture and the button bar - no frames or title row. The small gear next to Full opens that camera's settings.\n\n"
                "Super clean: only the pictures, nothing else. Tap a picture once to bring the bars back for 7 seconds; double-tap a picture for Full screen."))
        elif self.page == "themes":
            self.hdr_lbl.text = "[b]Themes[/b]"
            box.add_widget(self._choice_row((("box", "1. Box buttons"), ("pill", "2. Pill shape"), ("colorful", "3. Colorful")),
                                            self.shape_btns, "shape"))
            box.add_widget(self._label(
                "Box buttons: the earlier square-corner look.\n\nPill shape: rounded buttons and text boxes.\n\n"
                "Colorful: pill shape with bright coloured buttons and a warm background. Works with Dark and Light mode."))
        elif self.page == "appearance":
            self.hdr_lbl.text = "[b]Appearance[/b]"
            box.add_widget(self._choice_row((("dark", "Dark mode"), ("light", "Light mode")), self.theme_btns, "theme"))
        else:
            self.hdr_lbl.text = "[b]Need Help[/b]"
            from kivy.utils import escape_markup as esc
            box.add_widget(self._label("Messages the cameras showed earlier - newest first. Handy if a message box was closed by accident.",
                                       size="11sp"))
            if ERROR_LOG:
                clr = Button(text="Clear this list", size_hint_y=None, height=dp(40), font_size="12sp",
                             background_color=(0.45, 0.20, 0.20, 1))
                clr.bind(on_release=lambda x: self._clear_log())
                box.add_widget(clr)
            else:
                box.add_widget(self._label("[b]Nothing saved yet - no errors so far.[/b]", size="13sp", color=(1, 1, 1, 1)))
            for t, cam, msg in reversed(ERROR_LOG):
                txt = "[b]%s  -  %s[/b]\n%s" % (esc(datetime.fromtimestamp(t).strftime("%d %b  %H:%M")), esc(cam), esc(msg))
                ex = explain_error(msg)
                if ex:
                    txt += "\n[color=ffcc33]%s[/color]\n[i]What to do:[/i] %s" % (esc(ex[0]), esc(ex[2]))
                box.add_widget(self._label(txt, size="11sp", color=(1, 1, 1, 1)))
            box.add_widget(self._label("[b]All messages explained[/b]", size="13sp", color=(1, 1, 1, 1)))
            for _k, title, what, fix in ERROR_HELP:
                box.add_widget(self._label("[b]%s[/b]\n%s\n[i]Fix:[/i] %s" % (esc(title), esc(what), esc(fix)), size="11sp"))
        self.body.add_widget(sc)
        self._colour_choices()
        try:
            self.app_ref.theme_widget(self, st.get("theme", "dark") == "dark")
        except Exception:
            pass

    def _colour_choices(self):
        st = self.app_ref.settings
        for k, b in self.style_btns.items():
            b.background_color = (0.12, 0.55, 0.32, 1) if st["style"] == k else (0.22, 0.25, 0.30, 1)
        for k, b in self.theme_btns.items():
            b.background_color = (0.12, 0.55, 0.32, 1) if st["theme"] == k else (0.22, 0.25, 0.30, 1)
        for k, b in self.shape_btns.items():
            b.background_color = (0.12, 0.55, 0.32, 1) if st.get("shape", "pill") == k else (0.22, 0.25, 0.30, 1)

    def _clear_log(self):
        del ERROR_LOG[:]
        try:
            p = _err_path()
            if p:
                with open(p, "w") as f:
                    json.dump([], f)
        except Exception:
            pass
        self._show()

    def _set(self, key, val):
        self.app_ref.settings[key] = val
        self.app_ref.save_settings()
        self._colour_choices()
        if key == "style":
            self.app_ref.apply_style()
        elif key == "shape":
            set_button_shape(val)
            self.app_ref.apply_theme()
        else:
            self.app_ref.apply_theme()
            self._show()


class SetupScreen(Screen):
    def __init__(self, app_ref, **kwargs):
        super().__init__(name="setup", **kwargs)
        self.app_ref = app_ref
        self.tile = None
        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        top = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(8))
        self.hdr_lbl = Label(text="[b]Configure Camera[/b]", markup=True, font_size="16sp")
        top.add_widget(self.hdr_lbl)
        root.add_widget(top)

        scroll = ScrollView()
        form = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8))
        form.bind(minimum_height=form.setter("height"))
        def row(lbl_text, widget):
            box = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(6))
            box.add_widget(Label(text=lbl_text, size_hint_x=0.33, halign="left", font_size="13sp"))
            box.add_widget(widget)
            form.add_widget(box)

        self.name_in = PillInput(multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        row("Camera Name:", self.name_in)
        self.ip_in = PillInput(hint_text="e.g. 192.168.1.55", multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        row("IP Address:", self.ip_in)
        port_box = BoxLayout(spacing=dp(4))
        self.port_in = PillInput(text="554", hint_text="554", multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        self.pfind_btn = Button(text="Find", size_hint=(None, 1), width=dp(58), font_size="12sp", bold=True, background_color=(0.14, 0.52, 0.34, 1))
        self.pfind_btn.bind(on_release=lambda x: self._find_port(False))
        port_box.add_widget(self.port_in)
        port_box.add_widget(self.pfind_btn)
        row("RTSP Port:", port_box)
        self.user_in = PillInput(hint_text="Camera Username", multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        row("Username:", self.user_in)

        pass_box = BoxLayout(spacing=dp(4))
        self.pass_in = PillInput(hint_text="Camera Password", password=True, multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        self.eye_btn = Button(text="Show", size_hint=(None, 1), width=dp(58), font_size="12sp", background_color=(0.24, 0.28, 0.34, 1))
        self.eye_btn.bind(on_release=self._toggle_pass)
        pass_box.add_widget(self.pass_in)
        pass_box.add_widget(self.eye_btn)
        row("Password:", pass_box)

        # one clear step after IP / port / user / password: let the app work out the rest
        self.find_btn = Button(text="Find stream path & PTZ port", size_hint_y=None, height=dp(46), font_size="13sp",
                               bold=True, background_color=(0.14, 0.52, 0.34, 1))
        self.find_btn.bind(on_release=self._auto_find_stream)
        form.add_widget(self.find_btn)
        self.find_note = Label(text="Fill IP, port, user name and password above, then tap the green button. "
                                    "The fields below are filled in for you.", font_size="11sp", size_hint_y=None,
                               halign="left", color=(0.7, 0.74, 0.8, 1))
        self.find_note.bind(width=lambda i, w: setattr(i, "text_size", (w, None)))
        self.find_note.bind(texture_size=lambda i, ts: setattr(i, "height", ts[1] + dp(6)))
        form.add_widget(self.find_note)

        self.path_in = PillInput(hint_text="filled in automatically", multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        row("Stream Path:", self.path_in)
        self.ptz_port_in = PillInput(hint_text="filled in automatically (Tapo: 2020 | CP: 8000)", multiline=False, font_size="12sp", padding=[dp(8), dp(9)])
        row("PTZ Port:", self.ptz_port_in)
        self.brand_spin = PillSpinner(text="Select Brand Preset...", values=list(BRAND_PRESETS.keys()), font_size="12sp")
        self.brand_spin.bind(text=self._on_brand_pick)
        row("Brand (optional):", self.brand_spin)
        self.raw_in = PillInput(hint_text="Or paste full rtsp://... link", multiline=False, font_size="12sp", padding=[dp(8), dp(9)])
        row("Direct URL:", self.raw_in)

        rem_b = Button(text="Remove this camera (leave the slot empty)", size_hint_y=None, height=dp(44), font_size="12sp",
                       background_color=(0.65, 0.22, 0.22, 1))
        rem_b.bind(on_release=lambda x: show_info_popup(
            "Remove this camera?",
            "This clears the camera's saved details (IP, user name, password, ports) and stops it. The slot becomes empty "
            "and the next 'Scan Wi-Fi' / '+ Cam' will fill the first empty slot. Saved recordings are not deleted.",
            [("Yes, remove it", self._remove_camera)], dp(330)))
        form.add_widget(rem_b)
        scroll.add_widget(form)
        root.add_widget(scroll)

        btns = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
        back_b = Button(text="< Back", size_hint_x=0.2, background_color=(0.28, 0.31, 0.36, 1), font_size="13sp")
        back_b.bind(on_release=lambda x: self.app_ref.go_home())
        clear_b = Button(text="Clear", size_hint_x=0.18, background_color=(0.65, 0.22, 0.22, 1), font_size="13sp")
        clear_b.bind(on_release=self._clear_all)
        auto_b = Button(text="Auto-Detect & Play", size_hint_x=0.32, background_color=(0.14, 0.52, 0.34, 1), font_size="12sp", bold=True)
        auto_b.bind(on_release=self._auto_connect_full)
        save_b = Button(text="Save & Play", size_hint_x=0.30, background_color=(0.08, 0.55, 0.85, 1), font_size="14sp", bold=True)
        save_b.bind(on_release=self._apply)
        btns.add_widget(back_b)
        btns.add_widget(clear_b)
        btns.add_widget(auto_b)
        btns.add_widget(save_b)
        root.add_widget(btns)
        self.add_widget(root)
    def load_tile(self, tile, prefill_ip=None, prefill_port=None):
        self.tile = tile
        self.hdr_lbl.text = f"[b]Configure {tile.cam_name}[/b]"
        self.name_in.text = tile.cam_name
        self.ip_in.text = prefill_ip if prefill_ip is not None else tile.cam_ip
        self.port_in.text = str(prefill_port or tile.cam_port or "554")
        self.find_note.text = ("Fill IP, port, user name and password above, then tap the green button. "
                               "The fields below are filled in for you.")
        self.brand_spin.text = tile.brand_label
        self.path_in.text = tile.cam_path
        self.user_in.text = tile.cam_user
        self.pass_in.text = tile.cam_pass
        self.ptz_port_in.text = str(tile.ptz_port or "")
        self.raw_in.text = tile.custom_url

    def _remove_camera(self):
        t = self.tile
        t.stop_stream()
        t.cam_name, t.cam_ip, t.cam_port = f"Camera {t.cam_number}", "", "554"
        t.brand_label, t.cam_path, t.cam_user, t.cam_pass = "Select Brand Preset...", "", "", ""
        t.ptz_port, t.custom_url = "", ""
        t.ptz.connected = False
        t.refresh_header()
        self.app_ref.save_profiles()
        self.app_ref.go_home()

    def _find_port(self, deep):
        ip = self.ip_in.text.strip()
        if not ip:
            return show_info_popup("IP address is empty", "Type the camera's IP address first, then tap Find.\n\n" + IP_HELP, [], dp(340))
        self.pfind_btn.text = "..."

        def prog(pct):
            Clock.schedule_once(lambda dt: setattr(self.pfind_btn, "text", "%d%%" % pct), 0)

        def _t():
            ports = find_rtsp_ports(ip, deep=deep, progress=prog)
            Clock.schedule_once(lambda dt: self._port_found(ports, deep), 0)
        threading.Thread(target=_t, daemon=True).start()

    def _port_found(self, ports, deep):
        self.pfind_btn.text = "Find"
        if ports:
            self.port_in.text = str(ports[0])
            extra = ("\n\nOther video ports also answered: " + ", ".join(str(p) for p in ports[1:])) if len(ports) > 1 else ""
            return show_info_popup("Video (RTSP) port found",
                                   f"The camera answers on port {ports[0]}. It has been filled in for you.{extra}", [], dp(280))
        if deep:
            return show_info_popup("No video port found",
                "Even the full scan found no RTSP video port on this address. Check that the IP is right, that the camera is on "
                "and on the same Wi-Fi, and that RTSP / 'Camera Account' is switched on in the camera's own app.", [], dp(340))
        show_info_popup("Not on the usual ports",
            "None of the usual video ports answered. The installer may have set a custom port.\n\n"
            "I can test every port of this ONE camera (1-65535). It takes about a minute and only talks to this camera.",
            [("Deep scan", lambda: self._find_port(True))], dp(380))

    def _toggle_pass(self, *args):
        self.pass_in.password = not self.pass_in.password
        self.eye_btn.text = "Show" if self.pass_in.password else "Hide"

    def _on_brand_pick(self, spinner, val):
        path_val, ptz_val = BRAND_PRESETS.get(val, ("", ""))
        if path_val: self.path_in.text = path_val
        if ptz_val: self.ptz_port_in.text = ptz_val

    def _clear_all(self, *args):
        self.name_in.text = f"Camera {self.tile.cam_number}"
        self.ip_in.text = ""
        self.port_in.text = "554"
        self.brand_spin.text = "Select Brand Preset..."
        self.path_in.text = ""
        self.user_in.text = ""
        self.pass_in.text = ""
        self.ptz_port_in.text = ""
        self.raw_in.text = ""
    def _auto_find_stream(self, *args, then=None):
        """Ask the camera for its stream path / PTZ port using IP + port + user + password."""
        ip = self.ip_in.text.strip()
        u, pw, port = self.user_in.text.strip(), self.pass_in.text, self.port_in.text.strip() or "554"
        if not ip:
            return show_info_popup("IP address is empty", "Type the camera's IP address first.\n\n" + IP_HELP,
                                   [("Scan Wi-Fi", lambda: self.app_ref.open_scan_screen())], dp(340))
        if not u:
            return show_info_popup("User name needed",
                "The camera only tells its stream path to a logged-in user. Type the camera's user name and password "
                "(the CAMERA account, not your app login), then tap this button again.", [], dp(300))
        self.find_btn.text = "Finding..."
        self.find_btn.disabled = True

        def _t():
            ok, path, ptz_p = self.tile.ptz.auto_discover_camera(ip, u, pw, port)
            rp = getattr(self.tile.ptz, "last_rtsp_port", "")
            Clock.schedule_once(lambda dt: _done(ok, path, ptz_p, rp), 0)

        def _done(ok, path, ptz_p, rp):
            self.find_btn.text = "Find stream path & PTZ port"
            self.find_btn.disabled = False
            if ok and path:
                self.path_in.text = path
                if ptz_p:
                    self.ptz_port_in.text = ptz_p
                if rp:
                    self.port_in.text = rp
                self.find_note.text = "Found: path %s%s%s" % (path, ("  |  PTZ port " + ptz_p) if ptz_p else "",
                                                               ("  |  video port " + rp) if rp else "")
                if then:
                    then()
                return
            self.find_note.text = "Could not find the stream path automatically."
            show_info_popup("Stream path not found",
                "The camera did not tell me its stream path. Please check:\n"
                "- user name and password are the CAMERA account (wrong ones are the most common reason)\n"
                "- RTSP / ONVIF is switched on in the camera's own app\n"
                "- IP and RTSP port are right\n\n"
                "You can also type the path yourself, or paste the full link in Direct URL.",
                [("Save anyway", then)] if then else [], dp(420))
        threading.Thread(target=_t, daemon=True).start()

    def _validate(self, proceed):
        """Check every field; show a plain-language popup for the first problem, else call proceed()."""
        ip = self.ip_in.text.strip()
        port = self.port_in.text.strip() or "554"
        user = self.user_in.text.strip()
        if self.raw_in.text.strip():
            return proceed()                   # custom full URL: nothing to check here
        if not ip:
            return show_info_popup("IP address is empty", "Type the camera's IP address, for example 192.168.1.55.\n\n" + IP_HELP,
                                   [("Scan Wi-Fi", lambda: self.app_ref.open_scan_screen())], dp(360))
        is_ip = re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}", ip) is not None
        if is_ip:
            try:
                ipaddress.ip_address(ip)
            except ValueError:
                return show_info_popup("IP address looks wrong",
                    f"'{ip}' is not a valid IP address. Each of the 4 numbers must be 0-255 (like 192.168.1.55).\n\n" + IP_HELP, [], dp(380))
        elif not re.fullmatch(r"[A-Za-z0-9.\-]+", ip):
            return show_info_popup("IP address looks wrong",
                f"'{ip}' has characters that cannot be in an address. Use numbers and dots only, like 192.168.1.55.\n\n" + IP_HELP, [], dp(380))
        if not port.isdigit() or not (1 <= int(port) <= 65535):
            return show_info_popup("Port looks wrong",
                f"'{port}' is not a valid port. It must be a number from 1 to 65535.\n\n"
                "Most cameras use 554. CP Plus often uses 5543 or 8554. The video port is shown in the camera's app "
                "or in its RTSP / Onvif settings.", [], dp(320))

        def _after_reach(ok):
            if not ok:
                return show_info_popup("Can't reach the camera",
                    f"Nothing answered at {ip}:{port}.\n\n- Is the IP typed correctly?\n- Is the port right (554 for most cameras)?\n"
                    "- Is the camera on, and is this phone on the same Wi-Fi?\n\n" + IP_HELP,
                    [("Save anyway", lambda: self._check_login(user, proceed))], dp(450))
            self._check_login(user, proceed)
        def _t():
            ok = tcp_reachable(ip, port)
            Clock.schedule_once(lambda dt: _after_reach(ok), 0)
        threading.Thread(target=_t, daemon=True).start()

    def _check_login(self, user, proceed):
        if not user:
            return show_info_popup("User name is empty",
                "Cameras need the CAMERA account (not your app/cloud login). Create or view it in the camera's app: "
                "Tapo > Settings > Advanced Settings > Camera Account; EzyKam+ > Settings > Onvif / device account.",
                [("Save anyway", proceed)], dp(340))
        proceed()

    def _auto_connect_full(self, *args):
        if not self.ip_in.text.strip():
            return self._validate(lambda: None)
        self._validate(self._auto_connect_go)

    def _auto_connect_go(self):
        ip = self.ip_in.text.strip()
        u, pw, port = self.user_in.text.strip(), self.pass_in.text, self.port_in.text.strip() or "554"
        self._apply_now()
        self.tile.set_status("Auto-detecting...")
        def _t():
            ok, path, ptz_p = self.tile.ptz.auto_discover_camera(ip, u, pw, port)
            if ok and path:
                self.tile.cam_path = path
            if ptz_p: self.tile.ptz_port = ptz_p
            rp = getattr(self.tile.ptz, "last_rtsp_port", "")
            if rp: self.tile.cam_port = rp
            def _go(dt):
                self.app_ref.save_profiles()
                if ok and path:
                    self.tile.restart_stream()
                else:
                    self.tile.set_status("Auto-detect failed - check IP, port, user name and password in Setup")
            Clock.schedule_once(_go, 0)
        threading.Thread(target=_t, daemon=True).start()

    def _apply(self, *args):
        def _go():
            if self.raw_in.text.strip() or self.path_in.text.strip() or not self.ip_in.text.strip():
                self._apply_now()
            else:
                self._auto_find_stream(then=self._apply_now)     # no path yet: find it first, so the first Play works
        self._validate(_go)

    def _apply_now(self, *args):
        self.tile.cam_name = self.name_in.text.strip() or f"Camera {self.tile.cam_number}"
        self.tile.cam_ip = self.ip_in.text.strip()
        self.tile.cam_port = self.port_in.text.strip() or "554"
        self.tile.brand_label = self.brand_spin.text
        self.tile.cam_path = self.path_in.text.strip()
        self.tile.cam_user = self.user_in.text.strip()
        self.tile.cam_pass = self.pass_in.text
        self.tile.ptz_port = self.ptz_port_in.text.strip()
        self.tile.custom_url = self.raw_in.text.strip()
        self.tile.ptz.connected = False
        self.tile.refresh_header()
        self.app_ref.save_profiles()
        self.app_ref.go_home()
        if self.tile.get_rtsp_url(): self.tile.restart_stream()
        else: self.tile.stop_stream()
class ScanScreen(Screen):
    def __init__(self, app_ref, **kwargs):
        super().__init__(name="scan", **kwargs)
        self.app_ref = app_ref
        self.found_ips = set()

        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        top = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(8))
        hdr = Label(text="[b]Auto-Discover Wi-Fi Cameras[/b]", markup=True, font_size="15sp")
        top.add_widget(hdr)
        root.add_widget(top)

        self.status_lbl = Label(text="Tap Rescan to search your Wi-Fi...", size_hint_y=None, height=dp(28), font_size="12sp")
        root.add_widget(self.status_lbl)

        scroll = ScrollView()
        self.list_box = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8))
        self.list_box.bind(minimum_height=self.list_box.setter("height"))
        scroll.add_widget(self.list_box)
        root.add_widget(scroll)

        scan_row = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
        back_b = Button(text="< Back", size_hint_x=0.3, background_color=(0.28, 0.31, 0.36, 1), font_size="13sp")
        back_b.bind(on_release=lambda x: self.app_ref.go_home())
        rescan_b = Button(text="Rescan Wi-Fi Network", background_color=(0.12, 0.55, 0.32, 1), font_size="14sp", bold=True)
        rescan_b.bind(on_release=lambda x: self.start_scan())
        scan_row.add_widget(back_b)
        scan_row.add_widget(rescan_b)
        root.add_widget(scan_row)
        self.add_widget(root)
    def start_scan(self):
        self.found_ips.clear()
        self.list_box.clear_widgets()
        self.status_lbl.text = "Scanning Wi-Fi for RTSP & ONVIF cameras..."
        threading.Thread(target=self._scan, daemon=True).start()

    @mainthread
    def _add_row(self, ip, tag, rtsp_port=None):
        if ip in self.found_ips:
            return
        self.found_ips.add(ip)
        btn = Button(
            text=f"Setup Camera at {ip} ({tag})",
            size_hint_y=None,
            height=dp(48),
            background_color=(0.12, 0.45, 0.72, 1),
            font_size="14sp",
            bold=True,
        )
        btn.bind(on_release=lambda x, chosen_ip=ip, rp=rtsp_port: self.app_ref.open_setup_for_ip(chosen_ip, rp))
        self.list_box.add_widget(btn)

    def _scan(self):
        from concurrent.futures import ThreadPoolExecutor
        net = ipaddress.ip_network(f"{get_local_subnet()}/24", strict=False)
        onvif_ports = [(2020, "ONVIF 2020"), (8000, "ONVIF 8000"), (8899, "ONVIF 8899")]
        first = list(COMMON_RTSP_PORTS) + [p for p, _ in onvif_ports]

        def probe(ip_s):
            hit = False
            for port in first:                       # phase 1: is anything listening on a camera-like port?
                try:
                    with socket.create_connection((ip_s, port), timeout=0.4):
                        hit = True
                        break
                except Exception:
                    pass
            if not hit:
                return
            rtsp = find_rtsp_ports(ip_s)             # phase 2: which of them really speaks RTSP?
            if rtsp:
                self._add_row(ip_s, "video port %d" % rtsp[0], rtsp[0])
            else:
                self._add_row(ip_s, "video port unknown", None)

        with ThreadPoolExecutor(max_workers=96) as ex:
            list(ex.map(probe, [str(h) for h in net.hosts()]))
        Clock.schedule_once(lambda dt: setattr(self.status_lbl, "text", "Scan complete - tap a camera IP above"), 0)
class HelpScreen(Screen):
    def __init__(self, app_ref, **kwargs):
        super().__init__(name="help", **kwargs)
        self.app_ref = app_ref
        self.tile = None

        root = BoxLayout(orientation="vertical", padding=dp(12), spacing=dp(8))
        top = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(8))
        self.hdr_lbl = Label(text="[b]Camera Troubleshooting & PTZ Port[/b]", markup=True, font_size="14sp")
        top.add_widget(self.hdr_lbl)
        root.add_widget(top)

        self.info_lbl = Label(markup=True, halign="left", valign="top", font_size="12sp",
                              size_hint_y=None, padding=(dp(4), dp(4)))
        self.info_lbl.bind(width=lambda i, w: setattr(i, "text_size", (w - dp(8), None)))
        self.info_lbl.bind(texture_size=lambda i, ts: setattr(i, "height", ts[1] + dp(12)))
        help_scroll = ScrollView(bar_width=dp(4))
        help_scroll.add_widget(self.info_lbl)
        root.add_widget(help_scroll)

        chips = GridLayout(cols=2, size_hint_y=None, height=dp(84), spacing=dp(6))
        for label, port_str in [
            ("TP-Link Tapo (2020)", "2020"),
            ("CP Plus / Dahua (8000)", "8000"),
            ("Hikvision / Standard (80)", "80"),
            ("V380 / Yoosee (8899/5000)", "8899"),
        ]:
            b = Button(text=label, font_size="11sp", background_color=(0.18, 0.24, 0.32, 1))
            b.bind(on_release=lambda x, p=port_str: setattr(self.port_in, "text", p))
            chips.add_widget(b)
        root.add_widget(chips)
        row = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(8))
        row.add_widget(Label(text="ONVIF PTZ Port:", size_hint_x=0.42, font_size="13sp"))
        self.port_in = PillInput(hint_text="e.g. 2020", multiline=False, font_size="14sp", padding=[dp(8), dp(9)])
        row.add_widget(self.port_in)
        root.add_widget(row)

        btns = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
        back_b = Button(text="< Back", size_hint_x=0.5, background_color=(0.28, 0.31, 0.36, 1), font_size="13sp")
        back_b.bind(on_release=lambda x: self.app_ref.go_home())
        btns.add_widget(back_b)
        setup_b = Button(text="Edit Camera Setup", background_color=(0.08, 0.55, 0.85, 1), font_size="13sp")
        setup_b.bind(on_release=lambda x: self.app_ref.open_setup_for_tile(self.tile))
        retry_b = Button(text="Save PTZ & Retry", background_color=(0.12, 0.55, 0.32, 1), font_size="13sp", bold=True)
        retry_b.bind(on_release=self._save_ptz)
        btns.add_widget(setup_b)
        btns.add_widget(retry_b)
        root.add_widget(btns)
        self.add_widget(root)

    def load_tile(self, tile):
        self.tile = tile
        self.hdr_lbl.text = f"[b]Help — {tile.cam_name}[/b]"
        self.port_in.text = str(tile.ptz_port or "2020")
        raw_url = tile.get_rtsp_url()
        masked = re.sub(r":([^:@]+)@", ":****@", raw_url) if raw_url else "Not configured"
        from kivy.utils import escape_markup as esc
        last = getattr(tile, "last_error", "") or ""
        txt = f"[b]Current Stream URL:[/b]\n{esc(masked)}\n\n"
        if last:
            txt += f"[b][color=ffcc33]Last message from this camera:[/color][/b]\n{esc(last)}\n"
            ex = explain_error(last)
            if ex:
                txt += (f"\n[b]What it means:[/b] {esc(ex[0])}\n{esc(ex[1])}\n"
                        f"\n[b]What to do:[/b]\n{esc(ex[2])}\n")
            txt += "\n"
        txt += ("[b]Quick checklist if video or PTZ fails:[/b]\n"
                "1. Close the camera's official app (Tapo, EzyKam+, Yoosee and V380 allow only 1-2 viewers).\n"
                "2. Enable the Camera Account in the camera app (Settings > Advanced > Camera Account / RTSP).\n"
                "3. Phone and camera on the SAME Wi-Fi.\n"
                "4. For PTZ pick the brand's port below and tap Save PTZ & Retry. (These ports control the camera - "
                "they are NOT the video port. For the video port tap Find next to 'RTSP Port' in Setup.)\n\n"
                "[b]All messages explained[/b]\n")
        for _k, title, what, fix in ERROR_HELP:
            txt += f"\n[b]{esc(title)}[/b]\n{esc(what)}\n[i]Fix:[/i] {esc(fix)}\n"
        self.info_lbl.text = txt

    def _save_ptz(self, *args):
        if not self.tile:
            return
        self.tile.ptz_port = self.port_in.text.strip()
        self.app_ref.save_profiles()
        self.app_ref.go_home()
        url = self.tile.get_rtsp_url()
        if url:
            self.tile.set_status("Testing PTZ...")
            threading.Thread(target=self.tile._connect_ptz, args=(url, False), daemon=True).start()
class CameraCard(StyledCard):
    def __init__(self, cam_number, app_ref, **kwargs):
        super().__init__(orientation="vertical", padding=dp(8), spacing=dp(6),
                         bg_color=(0.11, 0.13, 0.16, 1), radius=12, **kwargs)
        self.cam_number = cam_number
        self.app_ref = app_ref

        self.cam_name = f"Camera {cam_number}"
        self.cam_ip = ""
        self.cam_port = "554"
        self.brand_label = "Select Brand Preset..."
        self.cam_path = ""
        self.cam_user = ""
        self.cam_pass = ""
        self.ptz_port = ""
        self.custom_url = ""
        self.quality = "HD"

        self.is_running = False
        self.user_stopped = True
        self.latest_frame = None
        self.last_error = ""
        self._immersive, self._clean, self._card_dark = False, False, True
        self._super, self._ptz_open, self._tap_ev = False, False, None
        self._zoom, self._pan, self._ztouches, self._pinch0 = 1.0, [0.0, 0.0], {}, None
        self._rec_ev, self._rec_path, self._rec_t0 = None, "", 0.0
        self._rec_resume = False
        self._retry_ev, self._retry_n, self._retry_left, self._manual_stop = None, 0, 0, False
        self._zoom_rect = None
        self.ptz = OnvifPTZController()
        self.audio = TwoWayAudioEngine(on_status_change=self.set_status, on_mic_end=self._mic_ended)
        self.native_player = (
            AndroidNativeRTSPPlayer(self.set_status, self._set_native_texture, self._start_cv_thread)
            if platform == "android" else None
        )
        self.compact_mode = False
        top = BoxLayout(size_hint_y=None, height=dp(36), spacing=dp(5))
        self.top_row = top
        self.title_lbl = Label(
            text=f"[b]{self.cam_name}[/b]",
            markup=True,
            halign="left",
            valign="middle",
            font_size="14sp",
            size_hint_x=0.38,
        )
        self.title_lbl.bind(size=self.title_lbl.setter("text_size"))

        self.badge_lbl = Label(
            text="OFFLINE",
            color=(0.6, 0.63, 0.68, 1),
            font_size="11sp",
            bold=True,
            size_hint_x=0.32,
        )

        self.qual_btn = Button(
            text="HD",
            size_hint=(None, 1),
            width=dp(38),
            font_size="11sp",
            bold=True,
            background_color=(0.18, 0.38, 0.62, 1),
        )
        self.qual_btn.bind(on_release=lambda x: self.toggle_quality())

        self.edit_btn = Button(
            text="Setup",
            size_hint=(None, 1),
            width=dp(52),
            font_size="11sp",
            background_color=(0.16, 0.45, 0.72, 1),
        )
        self.edit_btn.bind(on_release=lambda x: self.app_ref.open_setup_for_tile(self))
        self.gear_btn = GearButton(size_hint=(None, 1), width=dp(28))
        self.gear_btn.bind(on_release=lambda x: self.app_ref.open_settings_for_tile(self))

        for w in [self.title_lbl, self.badge_lbl, self.qual_btn, self.edit_btn, self.gear_btn]:
            top.add_widget(w)
        self.add_widget(top)
        self.video_area = FloatLayout()
        self.video_area._is_video_area = True
        with self.video_area.canvas.before:
            Color(0.04, 0.05, 0.07, 1)
            self._vid_bg = RoundedRectangle(pos=self.video_area.pos, size=self.video_area.size, radius=[dp(8)])
        self.video_area.bind(
            pos=lambda inst, val: setattr(self._vid_bg, "pos", val),
            size=lambda inst, val: setattr(self._vid_bg, "size", val),
        )

        self.video_img = VideoSurface(size_hint=(1, 1), pos_hint={"x": 0, "y": 0})
        if self.native_player:
            self.native_player.on_size = self._native_size
        self.video_img.bind(on_touch_down=self._on_video_tap)
        self.video_area.add_widget(self.video_img)
        self.placeholder_lbl = Label(
            text="Tap Setup or Play",
            color=(0.45, 0.48, 0.54, 1),
            font_size="12sp",
            pos_hint={"center_x": 0.5, "center_y": 0.56},
            halign="center",
        )
        self.placeholder_lbl.bind(width=lambda inst, w: setattr(inst, "text_size", (max(w - dp(16), 10), None)))
        self.video_area.add_widget(self.placeholder_lbl)
        self.diag_lbl = Label(text="", font_size="9sp", color=(0.55, 0.75, 0.55, 0.9), size_hint=(None, None),
                              size=(dp(340), dp(26)), pos_hint={"x": 0.01, "y": 0.0}, halign="left", valign="bottom")
        self.diag_lbl.bind(size=lambda i, v: setattr(i, "text_size", v))
        self.diag_lbl.opacity = 0
        self.video_area.add_widget(self.diag_lbl)
        self.badge_lbl.bind(on_touch_down=self._toggle_diag)
        Clock.schedule_interval(self._diag_tick, 1.0)
        Clock.schedule_interval(self._sync_tick, 1.0 / 60.0)

        self.help_btn = Button(
            text="Need Help?",
            size_hint=(None, None),
            size=(dp(170), dp(34)),
            pos_hint={"center_x": 0.5, "center_y": 0.34},
            font_size="11sp",
            background_color=(0.75, 0.42, 0.08, 1),
        )
        self.help_btn.opacity = 0
        self.help_btn.disabled = True
        self.help_btn.bind(on_release=lambda x: self.app_ref.open_help_for_tile(self))
        self.video_area.add_widget(self.help_btn)

        # PTZ controls live in their own strip BELOW the video (a native video view always draws
        # above Kivy widgets, so the old overlay forced us to shrink the picture).
        self.ptz_grid = GridLayout(cols=7, size_hint=(1, None), height=0, spacing=dp(3))
        self.ptz_grid.opacity = 0
        self.ptz_grid.disabled = True
        self.preset_row = GridLayout(cols=4, size_hint=(1, None), height=0, spacing=dp(3))
        self.preset_row.opacity = 0
        self.preset_row.disabled = True
        self._ptz_ev = None
        self._preset_ev = None
        self._preset_fired = False
        self._build_touch_ptz()
        self.add_widget(self.video_area)
        self.add_widget(self.ptz_grid)
        self.add_widget(self.preset_row)
        self.bot_bar = BoxLayout(size_hint_y=None, height=dp(38), spacing=dp(5))
        self.conn_btn = Button(text="Play", size_hint_x=0.16, font_size="11sp", bold=True, background_color=(0.12, 0.55, 0.32, 1))
        self.conn_btn.bind(on_release=lambda x: self.toggle_stream())
        self.spk_btn = IconToggleButton(kind="speaker", size_hint_x=0.13, background_color=(0.22, 0.25, 0.30, 1))
        self.spk_btn.bind(on_release=lambda x: self.toggle_quick_audio())
        self.talk_btn = IconToggleButton(kind="mic", size_hint_x=0.13, background_color=(0.22, 0.25, 0.30, 1))
        self.talk_btn.bind(on_release=lambda x: self.toggle_mic())
        self.ptz_btn = Button(text="PTZ", size_hint_x=0.14, font_size="11sp", background_color=(0.22, 0.25, 0.30, 1))
        self.ptz_btn.bind(on_release=lambda x: self.toggle_ptz_overlay())
        self.snap_btn = Button(text="Snap", size_hint_x=0.14, font_size="11sp", background_color=(0.22, 0.25, 0.30, 1))
        self.snap_btn.bind(on_release=lambda x: self.take_snapshot())
        self.rec_btn = Button(text="Rec", size_hint_x=0.14, font_size="11sp", background_color=(0.22, 0.25, 0.30, 1))
        self.rec_btn.bind(on_release=lambda x: self.toggle_recording())
        self.full_btn = Button(text="Full", size_hint_x=0.16, font_size="11sp", background_color=(0.22, 0.25, 0.30, 1))
        self.full_btn.bind(on_release=lambda x: self.app_ref.toggle_focus_card(self))

        for w in [self.conn_btn, self.spk_btn, self.talk_btn, self.ptz_btn, self.snap_btn, self.rec_btn, self.full_btn]:
            self.bot_bar.add_widget(w)
        self.cfg_btn = GearButton(size_hint=(None, 1), width=0)
        self.cfg_btn.opacity = 0
        self.cfg_btn.disabled = True
        self.cfg_btn.bind(on_release=lambda x: self.app_ref.open_settings_for_tile(self))
        self.bot_bar.add_widget(self.cfg_btn)
        self.add_widget(self.bot_bar)
    def set_immersive(self, on):
        """Landscape 'Full': hide the title row and padding so the picture fills the screen."""
        self._immersive = on
        self._chrome()

    def _chrome(self):
        sup = getattr(self, "_super", False)
        bar_hide = sup or self.compact_mode
        self.bot_bar.height = 0 if bar_hide else dp(38)
        self.bot_bar.opacity = 0 if bar_hide else 1
        self.bot_bar.disabled = bar_hide
        show_ptz = self._ptz_open and not sup
        self.ptz_grid.opacity = 1 if show_ptz else 0
        self.ptz_grid.disabled = not show_ptz
        self.ptz_grid.height = dp(44) if show_ptz else 0
        self.preset_row.opacity = 1 if show_ptz else 0
        self.preset_row.disabled = not show_ptz
        self.preset_row.height = dp(40) if show_ptz else 0
        hide = self._immersive or self._clean or sup
        self.top_row.height = 0 if hide else dp(36)
        self.top_row.opacity = 0 if hide else 1
        self.top_row.disabled = hide
        self.padding = 0 if self._immersive else (dp(2) if self._clean else dp(8))
        self.spacing = dp(2) if self._clean else dp(6)
        if self._clean:
            self._col.rgba = (0, 0, 0, 0)
        else:
            self._col.rgba = (card_tint(getattr(self, "_card_dark", True), True) or
                              (self.bg_color if getattr(self, "_card_dark", True) else (0.80, 0.84, 0.89, 1)))
        show_cfg = self._clean and not self.compact_mode
        self.cfg_btn.width = dp(30) if show_cfg else 0
        self.cfg_btn.opacity = 1 if show_cfg else 0
        self.cfg_btn.disabled = not show_cfg
        Clock.schedule_once(lambda dt: self._redraw_gears(), 0.05)

    def _redraw_gears(self):
        for g in (getattr(self, "gear_btn", None), getattr(self, "cfg_btn", None)):
            if g is not None:
                g._trig()

    def set_compact_mode(self, compact):
        self.compact_mode = compact
        self.bot_bar.height = 0 if compact else dp(38)
        self.bot_bar.opacity = 0 if compact else 1
        self.bot_bar.disabled = compact
        self.gear_btn.width = 0 if compact else dp(28)
        self.gear_btn.opacity = 0 if compact else 1
        self.gear_btn.disabled = compact
        self.edit_btn.width = 0 if compact else dp(52)
        self.edit_btn.opacity = 0 if compact else 1
        self.edit_btn.disabled = compact
        self.qual_btn.width = 0 if compact else dp(38)
        self.qual_btn.opacity = 0 if compact else 1
        self.qual_btn.disabled = compact
        if hasattr(self, "cfg_btn"):
            self._chrome()

    def toggle_quality(self):
        self.quality = "SD" if self.quality == "HD" else "HD"
        self.qual_btn.text = self.quality
        self.qual_btn.background_color = (0.28, 0.32, 0.38, 1) if self.quality == "SD" else (0.18, 0.38, 0.62, 1)
        if not self.user_stopped and self.get_rtsp_url():
            self.restart_stream()

    # ---- pinch-to-zoom (digital) ---------------------------------------------------------
    def _zoom_apply(self):
        p = self.native_player
        if p is not None and p.nv is not None:
            p.nv.set_zoom(self._zoom, self._pan[0], self._pan[1])

    def reset_zoom(self):
        self._zoom, self._pan = 1.0, [0.0, 0.0]
        self._ztouches = {}
        self._pinch0 = None
        self._zoom_apply()

    def _clamp_pan(self):
        lim = (self._zoom - 1.0) / 2.0
        self._pan[0] = max(-lim, min(lim, self._pan[0]))
        self._pan[1] = max(-lim, min(lim, self._pan[1]))

    def on_touch_down(self, touch):
        if self.is_running and self.video_img.collide_point(*touch.pos) and self.app_ref.sm.current == "home":
            self._ztouches[touch.uid] = touch
            if len(self._ztouches) == 2:
                a, b = list(self._ztouches.values())
                self._pinch0 = (max(Vector(a.pos).distance(Vector(b.pos)), 1.0), self._zoom)
                return True
            if self._zoom > 1.02:
                if touch.is_double_tap:
                    self.reset_zoom()
                return True
        return super().on_touch_down(touch)

    def on_touch_move(self, touch):
        if touch.uid in self._ztouches:
            if len(self._ztouches) >= 2 and self._pinch0:
                a, b = list(self._ztouches.values())[:2]
                d = Vector(a.pos).distance(Vector(b.pos))
                self._zoom = max(1.0, min(6.0, self._pinch0[1] * d / self._pinch0[0]))
                if self._zoom < 1.02:
                    self._pan = [0.0, 0.0]
                self._clamp_pan()
                self._zoom_apply()
                return True
            if self._zoom > 1.02:
                w = max(float(self.video_img.width), 1.0)
                h = max(float(self.video_img.height), 1.0)
                self._pan[0] += touch.dx / w
                self._pan[1] -= touch.dy / h
                self._clamp_pan()
                self._zoom_apply()
                return True
        return super().on_touch_move(touch)

    def on_touch_up(self, touch):
        if touch.uid in self._ztouches:
            del self._ztouches[touch.uid]
            self._pinch0 = None
            if self._zoom < 1.05:
                self.reset_zoom()
        return super().on_touch_up(touch)

    # ---- recording -------------------------------------------------------------------------
    def toggle_recording(self):
        p = self.native_player
        if self._rec_ev is not None:
            self._rec_resume = False
            self._finish_recording("Rec saved: " + os.path.basename(self._rec_path))
            return
        if not (p and p.running and self.is_running):
            self.set_status("Rec: start the stream first")
            return
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        fname = f"Cam{self.cam_number}_{stamp}.mp4"
        folder = self.app_ref.rec_folder(self.cam_number)
        threading.Thread(target=self.app_ref.cleanup_old_recordings, args=(self.cam_number,), daemon=True).start()
        self._rec_path = os.path.join(folder, fname)
        ok, msg = p.start_recording(self._rec_path)
        self.set_status(msg)
        if not ok:
            return
        self._rec_t0 = time.time()
        self._aud_reported = False
        self.rec_btn.background_color = (0.85, 0.15, 0.15, 1)
        self._rec_ev = Clock.schedule_interval(self._rec_tick, 1.0)

    def _rec_tick(self, dt):
        p = self.native_player
        r = p.rec if p else None
        if r is None or not self.is_running:
            self._rec_resume = not self._manual_stop      # stream dropped: carry on in a new file once it is back
            self._finish_recording("Rec stopped (stream dropped): " + os.path.basename(self._rec_path))
            return False
        if r.failed:
            self._finish_recording("Rec failed: " + r.failed)
            return False
        sec = int(time.time() - self._rec_t0)
        self.rec_btn.text = "%d:%02d" % (sec // 60, sec % 60) if r.frames else "wait"
        if sec == 8 and not getattr(self, "_aud_reported", False):
            self._aud_reported = True
            sk = r.sink
            self.last_error = (f"Rec audio report: camera audio packets={r.audio_pkts}, "
                               f"encoder input={getattr(sk, 'pcm_in', 0)} dropped={getattr(sk, 'pcm_drop', 0)} "
                               f"AAC frames={getattr(sk, 'aac_out', 0)}, state={getattr(sk, 'audio_state', '?')}"
                               + (f", encoder error={sk.enc_err}" if getattr(sk, 'enc_err', '') else ""))
            print(self.last_error)
            log_error(self.cam_name, self.last_error)
        return True

    def _finish_recording(self, msg):
        if self._rec_ev is not None:
            self._rec_ev.cancel()
            self._rec_ev = None
        p = self.native_player
        frames = 0
        if p is not None:
            r = p.stop_recording()
            frames = getattr(r, "frames", 0) if r else 0
        self.rec_btn.text = "Rec"
        self.rec_btn.background_color = (0.22, 0.25, 0.30, 1)
        if frames == 0 and msg.startswith("Rec saved"):
            msg = "Rec: no video captured (try again)"
        self.set_status(msg)

    # ---- auto-reconnect --------------------------------------------------------------------
    def _cancel_retry(self):
        if self._retry_ev is not None:
            self._retry_ev.cancel()
            self._retry_ev = None

    def _schedule_retry(self, msg):
        low = msg.lower()
        if "401" in low or "wrong login" in low or self._manual_stop:
            return
        self._cancel_retry()
        n = self._retry_n
        delay = [4, 8, 15, 30][min(n, 3)]
        if "403" in low:
            delay = max(delay, 15)
        self._retry_n = n + 1
        self._retry_left = delay
        self._retry_ev = Clock.schedule_interval(self._retry_tick, 1.0)

    def _retry_tick(self, dt):
        self._retry_left -= 1
        if self._manual_stop:
            self._cancel_retry()
            return False
        if self._retry_left <= 0:
            self._cancel_retry()
            self.start_stream()
            return False
        self.badge_lbl.text = f"Retry in {self._retry_left}s"
        return True

    def _toggle_diag(self, instance, touch):
        if instance.collide_point(*touch.pos) and touch.is_double_tap:
            self.diag_lbl.opacity = 0 if self.diag_lbl.opacity > 0 else 1
        return False

    def _on_video_tap(self, instance, touch):
        if self.video_img.collide_point(*touch.pos):
            if touch.is_double_tap:
                if self._tap_ev is not None:
                    self._tap_ev.cancel()
                    self._tap_ev = None
                self.app_ref.toggle_focus_card(self)
                return True
            if self.app_ref.settings.get("style") == "super" and not self.app_ref._peek:
                if self._tap_ev is not None:
                    self._tap_ev.cancel()
                self._tap_ev = Clock.schedule_once(lambda dt: self.app_ref.peek_ui(), 0.35)
        return False
    def refresh_header(self):
        self.title_lbl.text = f"[b]{self.cam_name}[/b]"

    def get_rtsp_url(self):
        return build_rtsp_url(
            self.cam_ip,
            self.cam_port,
            self.cam_path,
            self.cam_user,
            self.cam_pass,
            self.custom_url,
            self.quality,
        )

    def _show_ip_popup(self):
        if time.time() - getattr(self, "_ip_pop_t", 0) < 60:
            return
        self._ip_pop_t = time.time()
        try:
            _, h, p, _, _, _ = parse_rtsp_safe(self.get_rtsp_url())
        except Exception:
            h, p = self.cam_ip, self.cam_port
        show_info_popup(
            f"Can't reach {self.cam_name or 'camera'}",
            f"The app could not connect to {h}:{p}.\n\n"
            "Most likely:\n"
            "- the IP address or port is typed wrong,\n"
            "- the camera is switched off or offline,\n"
            "- the phone is not on the same Wi-Fi as the camera (mobile data won't work).\n\n"
            "Usual port: 554 (CP Plus often 5543 or 8554).\n\n" + IP_HELP,
            [("Open Setup", lambda: self.app_ref.open_setup_for_tile(self)),
             ("Scan Wi-Fi", lambda: self.app_ref.open_scan_screen())], height=dp(470))

    def _show_login_popup(self):
        if time.time() - getattr(self, "_login_pop_t", 0) < 20:
            return
        self._login_pop_t = time.time()
        from kivy.uix.popup import Popup
        box = BoxLayout(orientation="vertical", spacing=dp(10), padding=dp(12))
        lbl = Label(text=f"{self.cam_name or 'This camera'} rejected the user name or password.\n\n"
                         "Open Setup and re-enter them (use the camera account, not your cloud login).",
                    halign="center", valign="middle", font_size="14sp")
        lbl.bind(size=lambda l, sz: setattr(l, "text_size", (sz[0], None)))
        box.add_widget(lbl)
        row = BoxLayout(size_hint_y=None, height=dp(46), spacing=dp(8))
        pop = Popup(title="Wrong user name or password", content=box, size_hint=(0.9, None), height=dp(280))
        b_setup = Button(text="Open Setup", background_color=(0.16, 0.45, 0.72, 1))
        b_close = Button(text="Close")
        b_setup.bind(on_release=lambda x: (pop.dismiss(), self.app_ref.open_setup_for_tile(self)))
        b_close.bind(on_release=lambda x: pop.dismiss())
        row.add_widget(b_setup)
        row.add_widget(b_close)
        box.add_widget(row)
        theme_popup(pop)
        pop.open()

    def _make_ptz_btn(self, label, pan=0.0, tilt=0.0, zoom=0.0):
        b = Button(text=label, font_size="12sp", bold=True, background_color=(0.12, 0.14, 0.18, 0.90))
        d = (1.0 if pan > 0 else -1.0 if pan < 0 else 0.0,
             1.0 if tilt > 0 else -1.0 if tilt < 0 else 0.0,
             1.0 if zoom > 0 else -1.0 if zoom < 0 else 0.0)
        b.bind(on_press=lambda x: self._ptz_press(d))
        b.bind(on_release=lambda x: self._ptz_release())
        return b

    # Gentle PTZ: a tap = a small nudge; holding speeds up gradually (0.12 -> 0.6 over ~2 s)
    def _ptz_speed(self):
        return min(0.35 + 0.1 * self._ptz_n, 0.8)

    def _ptz_send(self):
        f = self._ptz_speed()
        p, t, z = self._ptz_dir
        self.ptz.move(pan=p * f, tilt=t * f, zoom=z * f)

    def _ptz_press(self, d):
        self._ptz_dir = d
        self._ptz_n = 0
        self._ptz_t0 = time.time()
        if self._ptz_ev:
            self._ptz_ev.cancel()
        self._ptz_send()

        def _tick(dt):
            self._ptz_n += 1
            self._ptz_send()
        self._ptz_ev = Clock.schedule_interval(_tick, 0.3)

    def _ptz_release(self):
        if self._ptz_ev:
            self._ptz_ev.cancel()
            self._ptz_ev = None
        held = time.time() - getattr(self, "_ptz_t0", 0)
        if held < 0.25:      # a quick tap: let the camera actually move for a moment, then stop
            Clock.schedule_once(lambda dt: self.ptz.stop(), 0.25 - held)
        else:
            self.ptz.stop()

    def _make_preset_btn(self, slot):
        b = Button(text=f"View {slot}", font_size="11sp", background_color=(0.16, 0.30, 0.46, 1))
        b.bind(on_press=lambda x: self._preset_down(slot))
        b.bind(on_release=lambda x: self._preset_up(slot))
        return b

    def _preset_down(self, slot):
        self._preset_fired = False
        if self._preset_ev:
            self._preset_ev.cancel()
        self._preset_ev = Clock.schedule_once(lambda dt: self._preset_save(slot), 0.9)

    def _preset_up(self, slot):
        if self._preset_ev:
            self._preset_ev.cancel()
            self._preset_ev = None
        if not self._preset_fired:
            self._preset_run(self.ptz.goto_preset, slot)

    def _preset_save(self, slot):
        self._preset_fired = True
        self._preset_run(self.ptz.set_preset, slot)

    def _preset_run(self, fn, slot):
        def _t():
            ok, msg = fn(slot)
            self.set_status(msg)
            Clock.schedule_once(lambda dt: self._restore_idle_badge(), 3.0)
        threading.Thread(target=_t, daemon=True).start()

    def _build_touch_ptz(self):
        self.ptz.store_path = os.path.join(self.app_ref.user_data_dir, "ptz_presets.json")
        self.ptz.on_error = self._ptz_error
        self.ptz_grid.add_widget(self._make_ptz_btn("LEFT", pan=-1))
        self.ptz_grid.add_widget(self._make_ptz_btn("UP", tilt=1))
        self.ptz_grid.add_widget(self._make_ptz_btn("DOWN", tilt=-1))
        self.ptz_grid.add_widget(self._make_ptz_btn("RIGHT", pan=1))
        stop_b = Button(text="STOP", font_size="11sp", bold=True, background_color=(0.72, 0.18, 0.18, 0.92))
        stop_b.bind(on_release=lambda x: self._ptz_release())
        self.ptz_grid.add_widget(stop_b)
        self.ptz_grid.add_widget(self._make_ptz_btn("Z+", zoom=1))
        self.ptz_grid.add_widget(self._make_ptz_btn("Z-", zoom=-1))
        for n in range(1, 5):
            self.preset_row.add_widget(self._make_preset_btn(n))

    def _ptz_error(self, msg):
        if time.time() - getattr(self, "_ptz_err_t", 0) > 3:
            self._ptz_err_t = time.time()
            self.set_status("PTZ: " + msg[:90])
            Clock.schedule_once(lambda dt: self._restore_idle_badge(), 3.0)

    def _ptz_extra(self):
        return dp(88) if self.ptz_grid.opacity > 0 else 0

    def _restore_cb(self, dt):
        if self.is_running or self.user_stopped:
            self._restore_idle_badge()

    def _restore_idle_badge(self):
        if (self.native_player and self.native_player.is_ready) or (self.is_running and self.latest_frame is not None):
            self.set_status("LIVE")
        elif self.is_running:
            self.set_status("Connecting...")
        else:
            self.set_status("OFFLINE")

    @mainthread
    def set_status(self, msg):
        if msg.startswith(("Err", "GL:", "UI:", "Timeout", "Stream Ended", "PTZ", "Talk", "Snap fail", "Rec",
                           "No video", "Native", "View")) and not msg.startswith("Rec saved"):
            self.last_error = msg
            log_error(self.cam_name, msg)
        if msg.startswith(("Saved", "Rec", "Snap", "View", "Going", "Snapshot")):
            try:
                Clock.unschedule(self._restore_cb)
            except Exception:
                pass
            Clock.schedule_once(self._restore_cb, 3.5)
        if msg in ("LIVE", "[ LIVE ]"):
            self.badge_lbl.text = "[ LIVE ]"
            self.badge_lbl.color = (0.18, 0.85, 0.42, 1)
            self.placeholder_lbl.opacity = 0
            self.help_btn.opacity = 0
            self.help_btn.disabled = True
        elif msg == "OFFLINE":
            self.badge_lbl.text = "OFFLINE"
            self.badge_lbl.color = (0.6, 0.63, 0.68, 1)
            self.video_img.hide()
            self.placeholder_lbl.text = "Tap Setup or Play"
            self.placeholder_lbl.opacity = 1
            self.help_btn.opacity = 0
            self.help_btn.disabled = True
        else:
            short = None
            if msg.startswith("Err:") and ("401" in msg or "nauthor" in msg):
                msg = "Err:Camera rejected the login (401). Open Setup and re-enter user name / password."
                short = "Err: wrong login (401)"
            if short == "Err: wrong login (401)":
                Clock.schedule_once(lambda dt: self._show_login_popup(), 0.3)
            low_m = msg.lower()
            if "stream ended" not in low_m and any(k in low_m for k in (
                    "not reachable", "resolve", "refused", "unreachable", "network_connection", "timeout (12s)")):
                Clock.schedule_once(lambda dt: self._show_ip_popup(), 0.3)
            if msg.startswith(("Err:", "GL:", "UI:", "Timeout", "Stream Ended")):
                self._mark_failed()
                self._schedule_retry(msg)
            self.badge_lbl.text = short or msg[:22]
            self.badge_lbl.color = (0.95, 0.72, 0.2, 1)
            if not self.is_running:
                self.placeholder_lbl.text = msg
                self.placeholder_lbl.opacity = 1
                if any(k in msg for k in ("Retrying", "Port", "Err", "Exo", "Timeout", "GL:", "UI:")):
                    self.help_btn.opacity = 1
                    self.help_btn.disabled = False

    def _native_rect(self):
        """Letter-boxed video rectangle in ANDROID pixels (origin top-left), or None if hidden."""
        a = self.video_img
        if a.parent is None or self.parent is None or self.get_root_window() is None or a.width < 8 or a.height < 8:
            return None
        if self.app_ref.sm.current != "home":
            return None
        try:
            from kivy.uix.dropdown import DropDown
            from kivy.uix.modalview import ModalView
            if any(isinstance(c, (DropDown, ModalView)) for c in Window.children):
                return None  # a Kivy menu/popup is open: native video would draw over it
        except Exception:
            pass
        x0, y0 = a.to_window(a.x, a.y)
        w, h = float(a.width), float(a.height)
        if w < 8:
            return None
        tw, th = self.video_img._aspect
        fw, fh = w, w * th / tw
        if fh > h:
            fh, fw = h, h * tw / th
        fx, fy = x0 + (w - fw) / 2.0, y0 + (h - fh) / 2.0
        ca = self.app_ref.content_area
        cx, cy = ca.to_window(ca.x, ca.y)
        if fy < cy - 2 or fy + fh > cy + ca.height + 2 or fx < cx - 2 or fx + fw > cx + ca.width + 2:
            return None  # partly scrolled out of view -> hide
        return (int(fx), int(Window.height - (fy + fh)), int(fw), int(fh))

    def _sync_tick(self, dt):
        p = self.native_player
        if not p or not p.use_native or p.nv is None:
            return
        try:
            r = self._native_rect() if p.running else None
            if r is not None and self._zoom != 1.0 and self._zoom_rect is not None and self._zoom_rect != r[2:]:
                self.reset_zoom()
            self._zoom_rect = r[2:] if r is not None else None
            p.set_bounds(r)
        except Exception as e:
            print("sync_tick:", e)

    def _diag_tick(self, dt):
        try:
            if self.native_player and self.native_player.running:
                sh = getattr(self.video_img.canvas.shader, "success", "?")
                self.diag_lbl.text = f"{self.native_player.diag()} {self.audio.talk_diag}"
            else:
                self.diag_lbl.text = self.audio.talk_diag
        except Exception:
            pass

    def _mark_failed(self):
        self.is_running = False
        self.user_stopped = True
        self.video_img.hide()
        self.conn_btn.text = "Play"
        self.conn_btn.background_color = (0.12, 0.55, 0.32, 1)

    @mainthread
    def _native_size(self, w, h):
        self._retry_n = 0          # real video arrived: connection is healthy again
        if self._rec_resume and self._rec_ev is None:
            self._rec_resume = False
            Clock.schedule_once(lambda dt: self.toggle_recording(), 1.0)
        self.video_img.set_aspect(w, h)

    def toggle_quick_audio(self):
        url = self.get_rtsp_url()
        if not self.is_running or not url:
            self.set_status("Start stream first")
            return
        active = self.audio.toggle_speaker(url)
        self.spk_btn.set_state(active, (0.12, 0.55, 0.32, 1))
        if not active:
            self._restore_idle_badge()

    def _mic_ended(self):
        try:
            self.talk_btn.set_state(False, (0.78, 0.20, 0.20, 1))
        except Exception:
            pass

    def toggle_mic(self):
        url = self.get_rtsp_url()
        if not self.is_running or not url:
            self.set_status("Start stream first")
            return
        active = self.audio.toggle_mic(url)
        self.talk_btn.set_state(active, (0.78, 0.20, 0.20, 1))
        if not active:
            self._restore_idle_badge()

    def toggle_ptz_overlay(self):
        visible = self.ptz_grid.opacity > 0
        self._ptz_open = not visible
        self.ptz_grid.opacity = 0 if visible else 1
        self.ptz_grid.disabled = visible
        self.ptz_grid.height = 0 if visible else dp(44)
        self.preset_row.opacity = 0 if visible else 1
        self.preset_row.disabled = visible
        self.preset_row.height = 0 if visible else dp(40)
        if self.size_hint_y is None:      # Feed: grow/shrink the card so the video keeps its size
            self.app_ref.equalize_heights()
        self.ptz_btn.background_color = (0.22, 0.25, 0.30, 1) if visible else (0.12, 0.52, 0.82, 1)
        if visible:
            self.ptz.stop()
            self._restore_idle_badge()
        elif not self.ptz.connected:
            url = self.get_rtsp_url()
            if url:
                threading.Thread(target=self._connect_ptz, args=(url, True), daemon=True).start()
            else:
                self.app_ref.open_help_for_tile(self)

    def _connect_ptz(self, url, open_guide_on_fail=True):
        ok, msg = self.ptz.connect(url, custom_port=self.ptz_port)
        self.set_status(msg)
        if not ok and open_guide_on_fail:
            Clock.schedule_once(lambda dt: self.app_ref.open_help_for_tile(self), 0.1)

    def take_snapshot(self):
        p = self.native_player
        if p and p.use_native and p.nv is not None and p.nv.view is not None and p.running:
            stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            fname = f"Cam{self.cam_number}_{stamp}.png"
            folder = "/sdcard/Pictures" if os.path.isdir("/sdcard/Pictures") else self.app_ref.user_data_dir
            path = os.path.join(folder, fname)

            def _done(ok, msg, _fb=os.path.join(self.app_ref.user_data_dir, fname)):
                if ok:
                    self.set_status("Saved " + os.path.basename(msg))
                elif folder != self.app_ref.user_data_dir and not getattr(self, "_snap_retry", False):
                    self._snap_retry = True       # Pictures not writable -> app folder
                    p.nv.snapshot(_fb, _done)
                else:
                    self._snap_retry = False
                    self.set_status("Snap fail: " + msg)
            self._snap_retry = False
            p.nv.snapshot(path, _done)
            return
        if self.latest_frame is None:
            self.set_status("No video frame")
            return
        folder = "/sdcard/Pictures" if os.path.exists("/sdcard/Pictures") else "."
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        fname = os.path.join(folder, f"Cam{self.cam_number}_{stamp}.png")
        cv2.imwrite(fname, self.latest_frame)
        self.set_status("Snapshot Saved")

    def toggle_stream(self):
        if not self.user_stopped:
            self.stop_stream()
        else:
            self.start_stream()

    def restart_stream(self):
        self.stop_stream()
        Clock.schedule_once(lambda dt: self.start_stream(), 0.3)

    def start_stream(self):
        url = self.get_rtsp_url()
        if not url:
            self.app_ref.open_setup_for_tile(self)
            return
        self._cancel_retry()
        self._manual_stop = False
        self.user_stopped = False
        self.conn_btn.text = "Stop"
        self.conn_btn.background_color = (0.78, 0.22, 0.22, 1)
        self.set_status("Connecting...")

        if platform == "android" and self.native_player:
            self.is_running = True
            try:
                _, ph, pp, _, _, _ = parse_rtsp_safe(url)
            except Exception:
                ph, pp = "", 0

            def _pre():
                ok = tcp_reachable(ph, pp) if ph else True
                Clock.schedule_once(lambda dt: self._after_precheck(url, ok), 0)
            threading.Thread(target=_pre, daemon=True).start()
        else:
            self._start_cv_thread(url)

    def _after_precheck(self, url, ok):
        if self.user_stopped:                  # user pressed Stop meanwhile
            return
        if not ok:
            self.set_status("Err:Camera not reachable (wrong IP or port?)")
            return
        self.native_player.start(url)
        self.audio.attach_native(self.native_player)

    def _start_cv_thread(self, url):
        if not self.user_stopped:
            threading.Thread(target=self._opencv_stream_loop, args=(url,), daemon=True).start()

    def stop_stream(self):
        self._manual_stop = True
        self._rec_resume = False
        self._cancel_retry()
        self._retry_n = 0
        if self._rec_ev is not None:
            self._finish_recording("Rec saved: " + os.path.basename(self._rec_path))
        self.reset_zoom()
        self.user_stopped = True
        self.is_running = False
        self.latest_frame = None
        if self.native_player:
            self.native_player.stop()
        self.audio.stop_all()
        self.spk_btn.set_state(False, (0.12, 0.55, 0.32, 1))
        self.talk_btn.set_state(False, (0.78, 0.20, 0.20, 1))
        self.conn_btn.text = "Play"
        self.conn_btn.background_color = (0.12, 0.55, 0.32, 1)
        self.set_status("OFFLINE")

    def _opencv_stream_loop(self, url):
        os.environ["OPENCV_FFMPEG_CAPTURE_OPTIONS"] = "rtsp_transport;tcp"
        while not self.user_stopped:
            cap = cv2.VideoCapture(url, cv2.CAP_FFMPEG)
            cap.set(cv2.CAP_PROP_BUFFERSIZE, 1)
            if not cap.isOpened():
                cap.release()
                self.is_running = False
                self.set_status("Retrying 4s...")
                time.sleep(4)
                continue
            self.is_running = True
            self.set_status("LIVE")
            while self.is_running and not self.user_stopped:
                ret, frame = cap.read()
                if not ret:
                    break
                self.latest_frame = frame.copy()
                rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                flipped = cv2.flip(rgb, 0)
                self._update_texture(flipped.tobytes(), frame.shape[1], frame.shape[0])
                time.sleep(0.025)
            self.is_running = False
            cap.release()
            if not self.user_stopped:
                self.set_status("Retrying 4s...")
                time.sleep(4)

    @mainthread
    def _set_native_texture(self, tex):
        if self.is_running:
            self.video_img.set_texture(tex, oes=True)

    @mainthread
    def _update_texture(self, buf, w, h):
        if not self.is_running:
            return
        tex = Texture.create(size=(w, h), colorfmt="rgb")
        tex.blit_buffer(buf, colorfmt="rgb", bufferfmt="ubyte")
        self.video_img.set_texture(tex, oes=False)

class MultiCamAndroidApp(App):
    def on_pause(self):
        return True

    def on_resume(self):
        android_keep_screen_on()
        return True

    def build(self):
        android_keep_screen_on()
        self.title = "simple-cam-viewerV6"
        Window.clearcolor = (0.06, 0.07, 0.09, 1)
        self.view_mode = "Grid"
        self.focused_card = None
        self.orientation_mode = "Auto"

        self.sm = ScreenManager(transition=NoTransition())
        self.home_screen = Screen(name="home")

        root = BoxLayout(orientation="vertical", spacing=dp(6), padding=dp(6))
        self.root_box = root
        nav = StyledCard(size_hint_y=None, height=dp(48), padding=dp(6), spacing=dp(6),
                         bg_color=(0.10, 0.12, 0.15, 1), radius=10)

        self.mode_spin = Button(
            text="Grid",
            size_hint_x=0.20,
            font_size="13sp",
            background_color=(0.16, 0.45, 0.72, 1),
        )
        self.mode_spin.bind(on_release=lambda b: setattr(
            b, "text", {"Grid": "2x2", "2x2": "3x3", "3x3": "Grid"}.get(b.text, "Grid")))
        self.mode_spin.bind(text=self.on_mode_change)

        self.orient_btn = Button(text="Rotate: Auto", size_hint_x=0.25, font_size="12sp", background_color=(0.20, 0.23, 0.28, 1))
        self.orient_btn.bind(on_release=self.cycle_orientation)

        scan_btn = Button(text="Scan Wi-Fi", size_hint_x=0.24, font_size="12sp", background_color=(0.20, 0.23, 0.28, 1))
        scan_btn.bind(on_release=lambda x: self.open_scan_screen())

        add_btn = Button(text="+ Cam", size_hint_x=0.22, font_size="13sp", bold=True, background_color=(0.12, 0.55, 0.32, 1))
        add_btn.bind(on_release=self.open_next_setup)

        app_gear = GearButton(size_hint_x=0.09)
        app_gear.bind(on_release=self.open_app_settings)
        for w in [self.mode_spin, self.orient_btn, scan_btn, add_btn, app_gear]:
            nav.add_widget(w)
        self.nav = nav
        root.add_widget(nav)

        self.content_area = BoxLayout(orientation="vertical")
        root.add_widget(self.content_area)
        self.home_screen.add_widget(root)

        self.cards = [CameraCard(i + 1, self) for i in range(MAX_CAMERAS)]
        self.setup_screen = SetupScreen(self)
        self.scan_screen = ScanScreen(self)
        self.help_screen = HelpScreen(self)
        self._peek, self._peek_ev, self._rerender_pending = False, None, False
        self.settings = {"style": "detailed", "theme": "dark", "cams": {}}
        self.load_settings()
        set_button_shape(self.settings.get("shape", "pill"))
        load_error_log()
        self.settings_screen = SettingsScreen(self)
        self.appsettings_screen = AppSettingsScreen(self)

        self.sm.add_widget(self.home_screen)
        self.sm.add_widget(self.setup_screen)
        self.sm.add_widget(self.scan_screen)
        self.sm.add_widget(self.help_screen)
        self.sm.add_widget(self.settings_screen)
        self.sm.add_widget(self.appsettings_screen)

        self.load_profiles()
        for c in self.cards:
            c._clean = self.settings.get("style") in ("clean", "super")
        Window.bind(on_touch_down=self._peek_touch)
        self.render_layout()
        self.apply_theme()
        self._last_landscape = Window.width > Window.height
        Window.bind(on_resize=self._on_win_resize)
        return self.sm

    def _on_win_resize(self, win, w, h):
        land = w > h
        if land != self._last_landscape:          # rotated: rebuild the tile layout once it has settled
            self._last_landscape = land
            Clock.schedule_once(lambda dt: self.render_layout(), 0.5)

    def go_home(self):
        self.sm.current = "home"
        if self.settings.get("style") == "super" or self.nav.height == 0:
            Clock.schedule_once(lambda dt: self.render_layout(), 0)
        if self.settings.get("theme") == "light":
            Clock.schedule_once(lambda dt: self.apply_theme(), 0.05)

    def open_setup_for_tile(self, tile, prefill_ip=None, prefill_port=None):
        self.setup_screen.load_tile(tile, prefill_ip=prefill_ip, prefill_port=prefill_port)
        self.sm.current = "setup"

    def open_next_setup(self, *args):
        target = next((c for c in self.cards if not c.get_rtsp_url()), self.cards[0])
        self.open_setup_for_tile(target)

    def open_setup_for_ip(self, ip, port=None):
        target = next((c for c in self.cards if not c.get_rtsp_url()), self.cards[0])
        self.open_setup_for_tile(target, prefill_ip=ip, prefill_port=port)

    def open_scan_screen(self):
        self.sm.current = "scan"
        self.scan_screen.start_scan()

    def open_settings_for_tile(self, tile):
        self.settings_screen.load_tile(tile)
        self.sm.current = "settings"

    def _settings_path(self):
        return os.path.join(self.user_data_dir, "app_settings.json")

    def load_settings(self):
        try:
            with open(self._settings_path()) as f:
                self.settings.update(json.load(f))
        except Exception:
            pass

    def save_settings(self):
        try:
            with open(self._settings_path(), "w") as f:
                json.dump(self.settings, f)
        except Exception as e:
            print("save settings:", e)

    def cam_cfg(self, n):
        c = self.settings.setdefault("cams", {}).setdefault(str(n), {})
        c.setdefault("rec_location", "gallery")
        c.setdefault("keep_days", 0)
        return c

    def rec_folder(self, n=1):
        loc = self.cam_cfg(n)["rec_location"]
        folder = None
        if loc == "external":
            ext = external_storage_dir()
            folder = os.path.join(ext, "Recordings") if ext else None
        elif loc == "app":
            folder = os.path.join(self.user_data_dir, "recordings")
        if folder is None:
            folder = "/sdcard/Movies" if platform == "android" else os.path.join(self.user_data_dir, "recordings")
        try:
            os.makedirs(folder, exist_ok=True)
            if os.access(folder, os.W_OK):
                return folder
        except Exception:
            pass
        fb = os.path.join(self.user_data_dir, "recordings")
        os.makedirs(fb, exist_ok=True)
        return fb

    def cleanup_old_recordings(self, n=None):
        nums = [n] if n else [c.cam_number for c in self.cards[:8]]
        for num in nums:
            days = int(self.cam_cfg(num).get("keep_days", 0) or 0)
            if days <= 0:
                continue
            limit = time.time() - days * 86400
            folders = {self.rec_folder(num), "/sdcard/Movies", os.path.join(self.user_data_dir, "recordings")}
            ext = external_storage_dir()
            if ext:
                folders.add(os.path.join(ext, "Recordings"))
            for fo in folders:
                try:
                    for name in os.listdir(fo):
                        if re.match(r"Cam%d_\d{8}_\d{6}\.mp4$" % num, name):
                            p = os.path.join(fo, name)
                            if os.path.getmtime(p) < limit:
                                os.remove(p)
                except Exception:
                    pass

    def open_app_settings(self, *a):
        self.appsettings_screen.refresh()
        self.sm.current = "appsettings"

    def peek_ui(self):
        """Super clean: a tap on the picture brings the bars back for a few seconds."""
        self._peek = True
        self.render_layout()
        self._arm_peek()

    def _arm_peek(self):
        if self._peek_ev is not None:
            self._peek_ev.cancel()
        self._peek_ev = Clock.schedule_once(self._end_peek, 7.0)

    def _end_peek(self, dt):
        self._peek_ev = None
        if self._peek and self.sm.current == "home":
            self._peek = False
            self.render_layout()

    def _peek_touch(self, win, touch):
        if self._peek:
            self._arm_peek()
        return False

    def apply_style(self):
        self._peek = False
        clean = self.settings.get("style") in ("clean", "super")
        for c in self.cards:
            c._clean = clean
        self.render_layout()

    def theme_widget(self, root, dark, skip_video=True):
        def soften(c):
            # dark neutral buttons -> soft slate in light mode; coloured ones (green/blue/red) stay
            if max(c[:3]) < 0.42 and (max(c[:3]) - min(c[:3])) < 0.25:
                return (c[0] * 0.45 + 0.42, c[1] * 0.45 + 0.46, c[2] * 0.45 + 0.54, c[3])
            return tuple(c)

        def walk(w):
            if isinstance(w, CameraCard):
                w._card_dark = dark
                w._chrome()
            elif isinstance(w, StyledCard):
                w._col.rgba = card_tint(dark) or (w.bg_color if dark else (1.0, 1.0, 1.0, 1))
            if isinstance(w, PillInput):
                w.set_theme(dark)
            elif isinstance(w, Button):
                cur = tuple(w.background_color)
                if cur[3] > 0.05 and not isinstance(w, GearButton):
                    if getattr(w, "_applied_bg", None) != cur:      # colour changed by the app meanwhile
                        w._orig_bg = cur
                    target = w._orig_bg if dark else soften(w._orig_bg)
                    w.background_color = target
                    w._applied_bg = tuple(target)
            elif isinstance(w, Label):
                if not hasattr(w, "_orig_color"):
                    w._orig_color = tuple(w.color)
                oc = w._orig_color
                if dark:
                    w.color = oc
                elif oc == (1, 1, 1, 1):
                    w.color = (0.05, 0.07, 0.10, 1)
                elif min(oc[:3]) > 0.55:
                    w.color = (0.25, 0.29, 0.35, 1)
            if skip_video and getattr(w, "_is_video_area", False):
                return                                  # labels drawn on the (always dark) video area keep their colours
            for ch in w.children:
                walk(ch)
        walk(root)

    def apply_theme(self):
        dark = self.settings.get("theme", "dark") == "dark"
        Window.clearcolor = (window_tint(dark) if is_colorful()
                             else ((0.06, 0.07, 0.09, 1) if dark else (0.91, 0.93, 0.96, 1)))
        for sc in self.sm.screens:
            self.theme_widget(sc, dark)
        for c in self.cards:
            if c.parent is None:
                self.theme_widget(c, dark)

    def open_help_for_tile(self, tile):
        self.help_screen.load_tile(tile)
        self.sm.current = "help"

    def cycle_orientation(self, *args):
        modes = ["Auto", "Portrait", "Landscape"]
        self.orientation_mode = modes[(modes.index(self.orientation_mode) + 1) % 3]
        self.orient_btn.text = f"Rotate: {self.orientation_mode}"
        if platform == "android":
            from jnius import autoclass
            PythonActivity = autoclass("org.kivy.android.PythonActivity")
            ActivityInfo = autoclass("android.content.pm.ActivityInfo")
            mapping = {
                "Auto": ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED,
                "Portrait": ActivityInfo.SCREEN_ORIENTATION_PORTRAIT,
                "Landscape": ActivityInfo.SCREEN_ORIENTATION_LANDSCAPE,
            }
            PythonActivity.mActivity.setRequestedOrientation(mapping[self.orientation_mode])

    def on_mode_change(self, spinner, val):
        self.focused_card = None
        self.view_mode = val
        self.render_layout()

    def toggle_focus_card(self, card):
        self.focused_card = None if self.focused_card == card else card
        card.full_btn.text = "Back" if self.focused_card == card else "Full"
        self.render_layout()

    def render_layout(self):
        self.content_area.clear_widgets()
        for c in self.cards:
            if c.parent:
                c.parent.remove_widget(c)

        land = Window.width > Window.height
        imm = bool(self.focused_card) and land
        sup = self.settings.get("style") == "super" and not self._peek and self.sm.current == "home"
        for c in self.cards:
            c._super = sup
            c.set_immersive(c is self.focused_card and imm)
        hide_nav = imm or sup
        nav_changed = (self.nav.height == 0) != hide_nav
        self.nav.height = 0 if hide_nav else dp(48)
        self.nav.opacity = 0 if hide_nav else 1
        self.nav.disabled = hide_nav
        self.root_box.padding = 0 if hide_nav else dp(6)
        if nav_changed and not self._rerender_pending:
            self._rerender_pending = True      # content area size is only known after the next layout pass
            def _again(dt):
                self._rerender_pending = False
                self.render_layout()
            Clock.schedule_once(_again, 0.15)
        if self.focused_card:
            self.focused_card.set_compact_mode(False)
            self.focused_card.size_hint_y = 1
            self.content_area.add_widget(self.focused_card)
            self._resync_native()
            return

        if self.view_mode == "Grid":
            scroll = ScrollView()
            feed_box = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(10), padding=[0, dp(2)])
            feed_box.bind(minimum_height=feed_box.setter("height"))
            configured = [c for c in self.cards if c.get_rtsp_url()]
            empty = [c for c in self.cards if c not in configured]
            need = max(4, len(configured) + 1)          # always show 4 tiles, plus one free tile after that
            visible_cards = sorted(configured + empty[:max(0, need - len(configured))], key=lambda c: c.cam_number)
            landscape = Window.width > Window.height
            if landscape:
                # two cameras side by side, each as tall as the screen (more rows scroll)
                feed_box = GridLayout(cols=2, size_hint_y=None, spacing=dp(8), padding=[0, dp(2)])
                feed_box.bind(minimum_height=feed_box.setter("height"))
                base_h = self.content_area.height if self.content_area.height > dp(150) else Window.height * 0.78
                base_h = max(dp(220), base_h - dp(6))
            else:
                base_h = dp(290)
            for c in visible_cards:
                c.set_compact_mode(False)
                c.size_hint_y = None
                c._base_h = base_h
                c.height = base_h + c._ptz_extra()
                feed_box.add_widget(c)
            scroll.add_widget(feed_box)
            self.content_area.add_widget(scroll)
            self.equalize_heights()
        else:
            r, c_cols = map(int, self.view_mode.split("x"))
            grid = GridLayout(cols=c_cols, spacing=dp(6))
            for i in range(r * c_cols):
                card = self.cards[i]
                card.set_compact_mode(True)
                card.size_hint_y = 1
                grid.add_widget(card)
            self.content_area.add_widget(grid)
        self._resync_native()

    def equalize_heights(self):
        land = Window.width > Window.height
        vis = [c for c in self.cards if c.parent is not None and c.size_hint_y is None]
        mx = max([c._ptz_extra() for c in vis] or [0])
        for c in vis:
            c.height = getattr(c, "_base_h", dp(290)) + (mx if land else c._ptz_extra())

    def _resync_native(self):
        def _go(dt):
            for c in self.cards:
                try:
                    if c.native_player and c.native_player.nv is not None:
                        c.native_player.nv._last_t = 0.0
                    c._sync_tick(0)
                except Exception:
                    pass
        for d in (0, 0.1, 0.3, 0.7):
            Clock.schedule_once(_go, d)

    def _profile_path(self):
        return os.path.join(self.user_data_dir, "cam_profiles_v2.json")

    def save_profiles(self):
        data = [{
            "name": c.cam_name,
            "ip": c.cam_ip,
            "port": c.cam_port,
            "brand": c.brand_label,
            "path": c.cam_path,
            "user": c.cam_user,
            "pass": c.cam_pass,
            "ptz_port": c.ptz_port,
            "custom_url": c.custom_url,
        } for c in self.cards]
        with open(self._profile_path(), "w") as f:
            json.dump(data, f)

    def load_profiles(self):
        if os.path.exists(self._profile_path()):
            with open(self._profile_path()) as f:
                for i, item in enumerate(json.load(f)[:MAX_CAMERAS]):
                    c = self.cards[i]
                    c.cam_name = item.get("name", f"Camera {i+1}")
                    c.cam_ip = item.get("ip", "")
                    c.cam_port = item.get("port", "554")
                    c.brand_label = item.get("brand", "Select Brand Preset...")
                    c.cam_path = item.get("path", "")
                    c.cam_user = item.get("user", "")
                    c.cam_pass = item.get("pass", "")
                    c.ptz_port = item.get("ptz_port", "")
                    c.custom_url = item.get("custom_url", "")
                    c.refresh_header()

    def on_stop(self):
        self.save_profiles()
        for c in self.cards:
            c.stop_stream()
            if c.native_player:
                c.native_player.release_surface()

if __name__ == "__main__":
    MultiCamAndroidApp().run()
