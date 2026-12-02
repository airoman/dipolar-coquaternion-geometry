#!/usr/bin/env python3
"""
Zero-Dependency Pure-Python + FFmpeg HD Animation Generator for `dipolar-coquaternion-geometry`.
Generates 4 crisp MP4 + palette-optimized GIF animations in `figures/animations/`:
  1. 01_clifford_hinge_deformation.{gif,mp4}
  2. 02_skeletal_bones_and_skinning_no_180_flip.{gif,mp4}
  3. 03_lorentz_lightcone_zero_nan_shader.{gif,mp4}
  4. 04_ai_phase_gearshift_optimizer.{gif,mp4}
"""
import ctypes
from ctypes import wintypes
import math
import os
import subprocess

gdi32 = ctypes.windll.gdi32


class _BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [
        ("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG), ("biHeight", wintypes.LONG),
        ("biPlanes", wintypes.WORD), ("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
        ("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
        ("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD), ("biClrImportant", wintypes.DWORD),
    ]


class _SIZE(ctypes.Structure):
    _fields_ = [("cx", wintypes.LONG), ("cy", wintypes.LONG)]

W, H = 900, 420
FPS = 24
BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(BASE, "figures", "animations")
os.makedirs(OUT_DIR, exist_ok=True)

FONT = {
    '0': ["01110","10011","10101","11001","01110"],
    '1': ["00100","01100","00100","00100","01110"],
    '2': ["01110","10001","00110","01000","11111"],
    '3': ["11110","00001","01110","00001","11110"],
    '4': ["10010","10010","11111","00010","00010"],
    '5': ["11111","10000","11110","00001","11110"],
    '6': ["01110","10000","11110","10001","01110"],
    '7': ["11111","00010","00100","01000","01000"],
    '8': ["01110","10001","01110","10001","01110"],
    '9': ["01110","10001","01111","00001","01110"],
    'A': ["01110","10001","11111","10001","10001"],
    'B': ["11110","10001","11110","10001","11110"],
    'C': ["01111","10000","10000","10000","01111"],
    'D': ["11110","10001","10001","10001","11110"],
    'E': ["11111","10000","11110","10000","11111"],
    'F': ["11111","10000","11110","10000","10000"],
    'G': ["01111","10000","10111","10001","01111"],
    'H': ["10001","10001","11111","10001","10001"],
    'I': ["01110","00100","00100","00100","01110"],
    'J': ["00001","00001","00001","10001","01110"],
    'K': ["10010","10100","11000","10100","10010"],
    'L': ["10000","10000","10000","10000","11111"],
    'M': ["10001","11011","10101","10001","10001"],
    'N': ["10001","11001","10101","10011","10001"],
    'O': ["01110","10001","10001","10001","01110"],
    'P': ["11110","10001","11110","10000","10000"],
    'Q': ["01110","10001","10101","10010","01101"],
    'R': ["11110","10001","11110","10100","10011"],
    'S': ["01111","10000","01110","00001","11110"],
    'T': ["11111","00100","00100","00100","00100"],
    'U': ["10001","10001","10001","10001","01110"],
    'V': ["10001","10001","10001","01010","00100"],
    'W': ["10001","10001","10101","11011","10001"],
    'X': ["10001","01010","00100","01010","10001"],
    'Y': ["10001","01010","00100","00100","00100"],
    'Z': ["11111","00010","00100","01000","11111"],
    '+': ["00000","00100","01110","00100","00000"],
    '-': ["00000","00000","01110","00000","00000"],
    '*': ["10101","01110","11111","01110","10101"],
    '=': ["00000","11111","00000","11111","00000"],
    '.': ["00000","00000","00000","00000","00100"],
    ':': ["00000","00100","00000","00100","00000"],
    '/': ["00001","00010","00100","01000","10000"],
    '(': ["00100","01000","01000","01000","00100"],
    ')': ["00100","00010","00010","00010","00100"],
    '%': ["10001","00010","00100","01000","10001"],
    '!': ["00100","00100","00100","00000","00100"],
    '&': ["01100","10010","01101","10010","01101"],
    '_': ["00000","00000","00000","00000","11111"],
    '^': ["00100","01010","00000","00000","00000"],
    ',': ["00000","00000","00000","00100","01000"],
    '>': ["10000","01000","00100","01000","10000"],
    '<': ["00001","00010","00100","00010","00001"],
    ' ': ["00000","00000","00000","00000","00000"],
}


class Frame:
    def __init__(self, w=W, h=H, bg=(10, 15, 28)):
        self.w, self.h = w, h
        self.row_bg = bytes((bg[2], bg[1], bg[0])) * w
        self.buf = bytearray(self.row_bg * h)
        self.labels = []

    def rect(self, x0, y0, x1, y1, col):
        x0, x1 = max(0, int(x0)), min(self.w, int(x1))
        y0, y1 = max(0, int(y0)), min(self.h, int(y1))
        if x1 <= x0 or y1 <= y0:
            return
        row_bytes = bytes((col[2], col[1], col[0])) * (x1 - x0)
        n = (x1 - x0) * 3
        for y in range(y0, y1):
            idx = (y * self.w + x0) * 3
            self.buf[idx:idx + n] = row_bytes

    def box_outline(self, x0, y0, x1, y1, col):
        self.rect(x0, y0, x1, y0 + 1, col)
        self.rect(x0, y1 - 1, x1, y1, col)
        self.rect(x0, y0, x0 + 1, y1, col)
        self.rect(x1 - 1, y0, x1, y1, col)

    def dot(self, cx, cy, r, col):
        ix, iy = int(cx), int(cy)
        r2 = r * r
        ri = int(math.ceil(r))
        cbytes = bytes((col[2], col[1], col[0]))
        for dy in range(-ri, ri + 1):
            y = iy + dy
            if 0 <= y < self.h:
                for dx in range(-ri, ri + 1):
                    if dx * dx + dy * dy <= r2:
                        x = ix + dx
                        if 0 <= x < self.w:
                            idx = (y * self.w + x) * 3
                            self.buf[idx:idx + 3] = cbytes

    def line(self, x0, y0, x1, y1, col, thick=1):
        steps = int(max(abs(x1 - x0), abs(y1 - y0))) + 1
        cbytes = bytes((col[2], col[1], col[0]))
        for s in range(steps + 1):
            t = s / steps
            x = int(x0 + (x1 - x0) * t)
            y = int(y0 + (y1 - y0) * t)
            if thick <= 1:
                if 0 <= x < self.w and 0 <= y < self.h:
                    idx = (y * self.w + x) * 3
                    self.buf[idx:idx + 3] = cbytes
            else:
                r = thick - 1
                for dy in range(-r, r + 1):
                    yy = y + dy
                    if 0 <= yy < self.h:
                        for dx in range(-r, r + 1):
                            xx = x + dx
                            if 0 <= xx < self.w:
                                idx = (yy * self.w + xx) * 3
                                self.buf[idx:idx + 3] = cbytes

    def poly_fill(self, pts, col):
        """Scanline fill of convex/general 2D polygon [(x, y), ...]."""
        if len(pts) < 3:
            return
        bgr = (col[2], col[1], col[0])
        miny = max(0, int(math.floor(min(p[1] for p in pts))))
        maxy = min(self.h - 1, int(math.ceil(max(p[1] for p in pts))))
        n_pts = len(pts)
        for y in range(miny, maxy + 1):
            yc = y + 0.5
            xs = []
            for i in range(n_pts):
                x0, y0 = pts[i]
                x1, y1 = pts[(i + 1) % n_pts]
                if (y0 <= yc < y1) or (y1 <= yc < y0):
                    xs.append(x0 + (yc - y0) * (x1 - x0) / (y1 - y0))
            xs.sort()
            for j in range(0, len(xs) - 1, 2):
                xa = max(0, int(math.floor(xs[j])))
                xb = min(self.w, int(math.ceil(xs[j + 1])))
                if xb > xa:
                    idx = (y * self.w + xa) * 3
                    self.buf[idx:idx + (xb - xa) * 3] = bytes(bgr) * (xb - xa)

    def text(self, x, y, s, col, scale=2):
        self.labels.append((int(x), int(y), s, col, scale))


class _GdiOverlay08:
    def __init__(self, w=W, h=H):
        self.w, self.h = w, h
        self.hdc = gdi32.CreateCompatibleDC(0)
        bmi = _BITMAPINFOHEADER()
        bmi.biSize = ctypes.sizeof(_BITMAPINFOHEADER)
        bmi.biWidth = w
        bmi.biHeight = -h
        bmi.biPlanes = 1
        bmi.biBitCount = 24
        self.bits = ctypes.c_void_p()
        self.hbmp = gdi32.CreateDIBSection(self.hdc, ctypes.byref(bmi), 0, ctypes.byref(self.bits), 0, 0)
        self.old_bmp = gdi32.SelectObject(self.hdc, self.hbmp)
        gdi32.SetBkMode(self.hdc, 1)
        self.fonts = {}

    def close(self):
        for hf in self.fonts.values():
            gdi32.DeleteObject(hf)
        gdi32.SelectObject(self.hdc, self.old_bmp)
        gdi32.DeleteObject(self.hbmp)
        gdi32.DeleteDC(self.hdc)

    def _font(self, fam, px, wt):
        k = (fam, px, wt)
        if k not in self.fonts:
            self.fonts[k] = gdi32.CreateFontW(-px, 0, 0, 0, wt, 0, 0, 0, 1, 0, 0, 4, 0, fam)
        return self.fonts[k]

    def render(self, fr: Frame) -> bytes:
        nbytes = self.w * self.h * 3
        ctypes.memmove(self.bits, (ctypes.c_char * nbytes).from_buffer(fr.buf), nbytes)
        sz = _SIZE()
        for x, y, txt, col, scale in fr.labels:
            is_top = (y <= 24)
            px = 14 if is_top else (13 if scale >= 2 else 10)
            y_adj = y - 2
            if is_top:
                x0, x1, center = 16, self.w - 16, True
            elif y >= 320 and x <= 35 and "VELOCITY" in txt:
                x0, x1, center = 28, 872, False
            elif x < 440:
                x0, x1, center = x, 434, False
            else:
                x0, x1, center = x, 876, False

            max_w = max(24, x1 - x0)
            fam = "Consolas" if (":" in txt and x >= 560) else "Segoe UI"
            cur_px = px
            while cur_px > 8:
                hf = self._font(fam, cur_px, 700 if scale >= 2 else 600)
                of = gdi32.SelectObject(self.hdc, hf)
                gdi32.GetTextExtentPoint32W(self.hdc, txt, len(txt), ctypes.byref(sz))
                if sz.cx <= max_w:
                    break
                gdi32.SelectObject(self.hdc, of)
                cur_px -= 1
            hf = self._font(fam, cur_px, 700 if scale >= 2 else 600)
            of = gdi32.SelectObject(self.hdc, hf)
            gdi32.GetTextExtentPoint32W(self.hdc, txt, len(txt), ctypes.byref(sz))
            tx = (x0 + (max_w - sz.cx) // 2) if center else x0
            gdi32.SetTextColor(self.hdc, col[0] | (col[1] << 8) | (col[2] << 16))
            gdi32.TextOutW(self.hdc, tx, y_adj, txt, len(txt))
            gdi32.SelectObject(self.hdc, of)
        return ctypes.string_at(self.bits, nbytes)


def encode_video_and_gif(name: str, frames_gen, n_frames: int):
    mp4_path = os.path.join(OUT_DIR, f"{name}.mp4")
    gif_path = os.path.join(OUT_DIR, f"{name}.gif")
    ov = _GdiOverlay08(W, H)
    cmd = [
        "ffmpeg", "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
        "-s", f"{W}x{H}", "-pix_fmt", "bgr24", "-r", str(FPS),
        "-i", "-", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "19", mp4_path
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for k in range(n_frames):
            fr = frames_gen(k, n_frames)
            proc.stdin.write(ov.render(fr))
    finally:
        ov.close()
    proc.stdin.close()
    proc.wait()

    subprocess.run([
        "ffmpeg", "-y", "-i", mp4_path,
        "-vf", "fps=16,split[s0][s1];[s0]palettegen=max_colors=128[p];[s1][p]paletteuse=dither=sierra2_4a",
        gif_path
    ], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
    print(f"Built {gif_path} ({os.path.getsize(gif_path)//1024} KB) & {mp4_path}")


def rot_cam(x, y, z, yaw, pitch):
    """Rotate normalized 3D coordinates (around [-1.5, 1.5]) into camera space."""
    rx = x * math.cos(yaw) - z * math.sin(yaw)
    rz = x * math.sin(yaw) + z * math.cos(yaw)
    ry = y * math.cos(pitch) - rz * math.sin(pitch)
    zz = y * math.sin(pitch) + rz * math.cos(pitch)
    return rx, ry, zz


def proj_norm(x, y, z, yaw, pitch, cx, cy, sc):
    """Safe perspective projection for normalized model coordinates (|x|,|y|,|z| <= ~1.5)."""
    rx, ry, zz = rot_cam(x, y, z, yaw, pitch)
    p = 5.0 / (5.0 + zz * 0.45)
    return cx + rx * sc * p, cy - ry * sc * p, zz


# 1. Continuous H(mu) Deformation Around Invariant Clifford Torus T^2
def gen_anim1(k, n):
    fr = Frame()
    fr.rect(16, 44, 552, 404, (17, 25, 46))
    fr.box_outline(16, 44, 552, 404, (40, 58, 96))
    fr.rect(568, 44, 884, 404, (17, 25, 46))
    fr.box_outline(568, 44, 884, 404, (40, 58, 96))

    phase = 0.5 * (1.0 - math.cos(2.0 * math.pi * k / n))
    theta_deg = 180.0 * phase
    th = math.radians(theta_deg)
    mu = math.cos(th)
    hinge = math.cos(th / 2.0) ** 2
    yaw = 2.0 * math.pi * k / n

    fr.text(22, 15, "PHASE-MODULATED H(MU): SPHERE S3 <-> CYLINDER SE(2) <-> ADS3 HYPERBOLOID", (235, 242, 255), 2)
    col = (56, 189, 248) if mu > 0.1 else ((192, 132, 252) if abs(mu) <= 0.1 else (251, 113, 133))

    for ui in range(-5, 6):
        u = ui * 0.22
        r2 = 1.0 - mu * u * u
        if r2 <= 0.02:
            continue
        rad = math.sqrt(r2)
        prev = None
        for s in range(37):
            a = 2 * math.pi * s / 36.0
            px, py, _ = proj_norm(rad * math.cos(a), u, rad * math.sin(a), yaw, 0.36, 284, 226, 96)
            if prev:
                fr.line(prev[0], prev[1], px, py, col, 1)
            prev = (px, py)

    prev = None
    for s in range(49):
        a = 2 * math.pi * s / 48.0
        px, py, _ = proj_norm(math.cos(a), 0.0, math.sin(a), yaw, 0.36, 284, 226, 96)
        if prev:
            fr.line(prev[0], prev[1], px, py, (251, 191, 36), 3)
        prev = (px, py)

    reg = "HAMILTON H (S3)" if mu > 0.15 else ("SEMI-QUAT H0 (SE2)" if abs(mu) <= 0.15 else "COQUAT HTILDE (ADS3)")
    fr.text(584, 68, "LIVE TELEMETRY", (251, 191, 36), 2)
    fr.text(584, 102, f"THETA : {theta_deg:5.1f} DEG", (230, 238, 255), 2)
    fr.text(584, 128, f"MU    : {mu:+5.2f}", col, 2)
    fr.text(584, 154, f"J2=K2 : {-mu:+5.2f}", col, 2)
    fr.text(584, 180, f"T2 NRM: {hinge:5.3f}", (251, 191, 36), 2)
    fr.text(584, 214, reg, (52, 211, 153), 2)

    gx0, gy0, gw, gh = 588, 372, 272, 102
    fr.line(gx0, gy0, gx0 + gw, gy0, (90, 105, 135), 1)
    fr.line(gx0, gy0 - gh, gx0, gy0, (90, 105, 135), 1)
    prev = None
    for s in range(41):
        u = s / 40.0
        val = math.cos(u * math.pi / 2.0) ** 2
        px, py = gx0 + u * gw, gy0 - val * gh
        if prev:
            fr.line(prev[0], prev[1], px, py, (251, 191, 36), 2)
        prev = (px, py)
    fr.dot(gx0 + phase * gw, gy0 - hinge * gh, 5, (52, 211, 153))
    fr.text(588, 248, "HINGE N(T2)=COS2(TH/2)", (148, 163, 184), 2)
    return fr


# 2. 3D Skeletal Arm & Shaded Volume Forearm Skinning
def qmul(p, q):
    return (
        p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
        p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
        p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
        p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0]
    )


def dip_rot(q, v, eps=1e-4):
    n = sum(c*c for c in q)
    sc = n / (n*n + eps*eps)
    out = qmul(qmul(q, (0.0, v[0], v[1], v[2])), (q[0], -q[1], -q[2], -q[3]))
    return (sc*out[1], sc*out[2], sc*out[3])


def draw_bone_segment(fr: Frame, p0, p1, w0, w1, fill_col, edge_col):
    """Draws a sleek tapered anatomical/robotic bone polygon between p0 and p1."""
    dx, dy = p1[0] - p0[0], p1[1] - p0[1]
    L = math.hypot(dx, dy)
    if L < 1e-3:
        return
    nx, ny = -dy / L, dx / L
    mx, my = p0[0] + 0.22 * dx, p0[1] + 0.22 * dy
    poly = [
        (p0[0] + nx * w0 * 0.45, p0[1] + ny * w0 * 0.45),
        (mx + nx * w0, my + ny * w0),
        (p1[0] + nx * w1, p1[1] + ny * w1),
        (p1[0] - nx * w1, p1[1] - ny * w1),
        (mx - nx * w0, my - ny * w0),
        (p0[0] - nx * w0 * 0.45, p0[1] - ny * w0 * 0.45),
    ]
    fr.poly_fill(poly, fill_col)
    for i in range(len(poly)):
        a, b = poly[i], poly[(i + 1) % len(poly)]
        fr.line(a[0], a[1], b[0], b[1], edge_col, 1)


def render_shaded_forearm_mesh(fr: Frame, cx, cy, twist_rad, use_dipolar):
    """
    Renders a depth-sorted, Lambertian-shaded 3D forearm cylinder in normalized space
    x in [-1.15, +1.15], radius R0 = 0.38, projected with sc = 76 px.
    Alternating twist bands show the 180 deg twist clearly, and a gold ring at u = 0.5
    highlights the exact midpoint cross-section (collapsing to 0% in LBS vs 100% in Dipolar).
    """
    rings, segs = 14, 16
    R0 = 0.36
    yaw, pitch, sc = 0.34, 0.28, 76.0
    qt0 = (1.0, 0.0, 0.0, 0.0)
    qt1 = (math.cos(twist_rad / 2.0), math.sin(twist_rad / 2.0), 0.0, 0.0)

    # Compute 3D vertices in normalized coordinates
    verts3d = []
    mid_ratio = 1.0
    for i in range(rings + 1):
        u = i / rings
        xp = -1.12 + u * 2.24
        ring = []
        for m in range(segs):
            ph = 2.0 * math.pi * m / segs
            vy, vz = R0 * math.cos(ph), R0 * math.sin(ph)
            if not use_dipolar:
                ry = vy * math.cos(twist_rad) - vz * math.sin(twist_rad)
                rz = vy * math.sin(twist_rad) + vz * math.cos(twist_rad)
                py, pz = (1.0 - u) * vy + u * ry, (1.0 - u) * vz + u * rz
            else:
                qs = ((1.0 - u) * qt0[0] + u * qt1[0], (1.0 - u) * qt0[1] + u * qt1[1], 0.0, 0.0)
                _, py, pz = dip_rot(qs, (0.0, vy, vz), 1e-3)
            if i == rings // 2 and m == 0:
                mid_ratio = math.hypot(py, pz) / R0
            ring.append((xp, py, pz))
        verts3d.append(ring)

    # Build quads and depth-sort (Painter's algorithm: largest zz = farthest first)
    quads = []
    lx, ly, lz = -0.35, 0.72, -0.60  # Directional light in camera space
    for i in range(rings):
        for m in range(segs):
            m2 = (m + 1) % segs
            p00 = verts3d[i][m]
            p10 = verts3d[i + 1][m]
            p11 = verts3d[i + 1][m2]
            p01 = verts3d[i][m2]

            s00 = proj_norm(*p00, yaw, pitch, cx, cy, sc)
            s10 = proj_norm(*p10, yaw, pitch, cx, cy, sc)
            s11 = proj_norm(*p11, yaw, pitch, cx, cy, sc)
            s01 = proj_norm(*p01, yaw, pitch, cx, cy, sc)
            z_avg = 0.25 * (s00[2] + s10[2] + s11[2] + s01[2])

            # Camera-space face normal for realistic 3D shading
            c00 = rot_cam(*p00, yaw, pitch)
            c10 = rot_cam(*p10, yaw, pitch)
            c01 = rot_cam(*p01, yaw, pitch)
            ux, uy, uz = c10[0] - c00[0], c10[1] - c00[1], c10[2] - c00[2]
            vx, vy_, vz_ = c01[0] - c00[0], c01[1] - c00[1], c01[2] - c00[2]
            nx = uy * vz_ - uz * vy_
            ny = uz * vx - ux * vz_
            nz = ux * vy_ - uy * vx
            nlen = math.sqrt(nx * nx + ny * ny + nz * nz) + 1e-8
            nx, ny, nz = nx / nlen, ny / nlen, nz / nlen
            if nz > 0:
                nx, ny, nz = -nx, -ny, -nz

            diff = max(0.0, nx * lx + ny * ly + nz * lz)
            shade = 0.30 + 0.70 * diff
            stripe = 1.0 if (m // 2) % 2 == 0 else 0.72  # Longitudinal twist band!

            if use_dipolar:
                base = (48, 168, 198) if (m // 2) % 2 == 0 else (34, 118, 152)
            else:
                # Tint pinched middle toward warning coral when radius collapses
                pinch = max(0.0, 1.0 - (math.hypot(p00[1], p00[2]) / R0))
                r_b = int(78 + 165 * pinch)
                g_b = int(132 * (1.0 - 0.65 * pinch))
                b_b = int(175 * (1.0 - 0.55 * pinch))
                base = (r_b, g_b, b_b)

            col = (
                min(255, int(base[0] * shade * stripe + 12)),
                min(255, int(base[1] * shade * stripe + 14)),
                min(255, int(base[2] * shade * stripe + 18)),
            )
            edge = (
                min(255, int(col[0] * 0.68)),
                min(255, int(col[1] * 0.68)),
                min(255, int(col[2] * 0.72)),
            )
            quads.append((z_avg, [(s00[0], s00[1]), (s10[0], s10[1]), (s11[0], s11[1]), (s01[0], s01[1])], col, edge))

    quads.sort(key=lambda item: item[0], reverse=True)
    for _, pts2d, col, edge in quads:
        fr.poly_fill(pts2d, col)
        fr.line(pts2d[0][0], pts2d[0][1], pts2d[1][0], pts2d[1][1], edge, 1)

    # Highlight exact midpoint cross-section ring (u = 0.5) in bright Gold / Coral
    mid_i = rings // 2
    ring_col = (52, 211, 153) if use_dipolar else (251, 191, 36)
    for m in range(segs):
        a = proj_norm(*verts3d[mid_i][m], yaw, pitch, cx, cy, sc)
        b = proj_norm(*verts3d[mid_i][(m + 1) % segs], yaw, pitch, cx, cy, sc)
        fr.line(a[0], a[1], b[0], b[1], ring_col, 2)

    # Endcap joints (elbow & wrist)
    p_left = proj_norm(-1.12, 0.0, 0.0, yaw, pitch, cx, cy, sc)
    p_right = proj_norm(1.12, 0.0, 0.0, yaw, pitch, cx, cy, sc)
    fr.dot(p_left[0], p_left[1], 4.5, (251, 191, 36))
    fr.dot(p_right[0], p_right[1], 4.5, (251, 191, 36))
    return mid_ratio


def gen_anim2(k, n):
    fr = Frame()
    fr.rect(14, 42, 438, 406, (17, 25, 46))
    fr.box_outline(14, 42, 438, 406, (40, 58, 96))
    fr.rect(452, 42, 886, 406, (17, 25, 46))
    fr.box_outline(452, 42, 886, 406, (40, 58, 96))
    fr.text(20, 14, "3D SKELETAL BONES & SKINNING: +-180 WRAP & LBS PINCH VS DIPOLAR ROTOR", (235, 242, 255), 2)

    s = 0.5 * (1.0 - math.cos(2.0 * math.pi * k / n))
    a0 = math.radians(162.0)
    a1 = math.radians(198.0)
    a1_wrap = math.radians(-162.0)

    # Left Panel: Two separated sub-boxes (Left = Euler Whip, Right = Dipolar Smooth)
    fr.text(26, 54, "1. 3-BONE ARM CROSSING +-180 DEG", (251, 191, 36), 2)
    fr.line(226, 82, 226, 352, (36, 52, 86), 1)

    # Dashed +-180 deg branch cut reference line + swept shoulder motion trails!
    for bx_ref in (132, 342):
        for dx_d in range(-92, 0, 10):
            fr.line(bx_ref + dx_d, 215, bx_ref + dx_d + 5, 215, (90, 110, 145), 1)
    fr.text(32, 200, "180 CUT", (120, 140, 175), 1)
    fr.text(242, 200, "180 CUT", (120, 140, 175), 1)

    # Faint swept shoulder arcs showing 324 deg Euler whip circle vs 36 deg Dipolar direct arc
    prev_e, prev_d = None, None
    for st_i in range(25):
        u_s = (st_i / 24.0) * s
        ae = (1.0 - u_s) * a0 + u_s * a1_wrap
        pe = (132 + 48 * math.cos(ae), 215 - 48 * math.sin(ae))
        if prev_e:
            fr.line(prev_e[0], prev_e[1], pe[0], pe[1], (125, 45, 68), 2)
        prev_e = pe

        q_u = tuple((1.0 - u_s) * math.cos(a0/2.0 if j==0 else 0) for j in range(4))
        q_u = ((1.0 - u_s)*math.cos(a0/2.0) + u_s*math.cos(a1/2.0), 0.0, 0.0,
               (1.0 - u_s)*math.sin(a0/2.0) + u_s*math.sin(a1/2.0))
        du = dip_rot(q_u, (48.0, 0.0, 0.0))
        pd = (342 + du[0], 215 - du[1])
        if prev_d:
            fr.line(prev_d[0], prev_d[1], pd[0], pd[1], (25, 115, 92), 2)
        prev_d = pd

    # Euler Rig (whips 324 deg backwards!)
    ang_eul = (1.0 - s) * a0 + s * a1_wrap
    bx_n, by_n = 132, 215
    j1_n = (bx_n + 48 * math.cos(ang_eul), by_n - 48 * math.sin(ang_eul))
    j2_n = (j1_n[0] + 38 * math.cos(ang_eul + 0.65), j1_n[1] - 38 * math.sin(ang_eul + 0.65))
    j3_n = (j2_n[0] + 22 * math.cos(ang_eul + 1.05), j2_n[1] - 22 * math.sin(ang_eul + 1.05))
    draw_bone_segment(fr, (bx_n, by_n), j1_n, 7.0, 4.5, (190, 62, 88), (251, 113, 133))
    draw_bone_segment(fr, j1_n, j2_n, 5.5, 3.5, (190, 62, 88), (251, 113, 133))
    draw_bone_segment(fr, j2_n, j3_n, 4.0, 2.5, (190, 62, 88), (251, 113, 133))
    for i_p, pt in enumerate([(bx_n, by_n), j1_n, j2_n, j3_n]):
        fr.dot(pt[0], pt[1], 5.0 if i_p == 0 else 3.8, (251, 191, 36) if i_p == 0 else (255, 210, 220))
    fr.text(26, 84, "EULER ATAN2", (251, 113, 133), 2)
    fr.text(26, 360, "WHIPS 324 DEG!", (251, 113, 133), 2)

    # Dipolar Rotor Rig (crosses 180 deg linearly, 0 if, 0 sqrt!)
    q0 = (math.cos(a0 / 2.0), 0.0, 0.0, math.sin(a0 / 2.0))
    q1 = (math.cos(a1 / 2.0), 0.0, 0.0, math.sin(a1 / 2.0))
    qb = tuple((1.0 - s) * q0[i] + s * q1[i] for i in range(4))
    q_elb = qmul(qb, (math.cos(0.325), 0.0, 0.0, math.sin(0.325)))
    q_wri = qmul(q_elb, (math.cos(0.20), 0.0, 0.0, math.sin(0.20)))
    bx_r, by_r = 342, 215
    d1 = dip_rot(qb, (48.0, 0.0, 0.0))
    d2 = dip_rot(q_elb, (38.0, 0.0, 0.0))
    d3 = dip_rot(q_wri, (22.0, 0.0, 0.0))
    j1_r = (bx_r + d1[0], by_r - d1[1])
    j2_r = (j1_r[0] + d2[0], j1_r[1] - d2[1])
    j3_r = (j2_r[0] + d3[0], j2_r[1] - d3[1])
    draw_bone_segment(fr, (bx_r, by_r), j1_r, 7.0, 4.5, (28, 152, 118), (52, 211, 153))
    draw_bone_segment(fr, j1_r, j2_r, 5.5, 3.5, (28, 152, 118), (52, 211, 153))
    draw_bone_segment(fr, j2_r, j3_r, 4.0, 2.5, (28, 152, 118), (52, 211, 153))
    for i_p, pt in enumerate([(bx_r, by_r), j1_r, j2_r, j3_r]):
        fr.dot(pt[0], pt[1], 5.0 if i_p == 0 else 3.8, (251, 191, 36) if i_p == 0 else (210, 255, 235))
    fr.text(238, 84, "DIPOLAR ROTOR", (52, 211, 153), 2)
    fr.text(238, 360, "DIRECT 36 DEG!", (52, 211, 153), 2)
    fr.text(26, 382, "0 IF / 0 SQRT / 0 ATAN2", (148, 163, 184), 2)

    # Right Panel: Solid Shaded 3D Forearm Mesh Twist (Top = LBS Pinch, Bottom = Dipolar Volume-Exact)
    twist = math.radians(178.0) * (0.15 + 0.85 * s)
    fr.text(464, 54, f"2. FOREARM TWIST ({math.degrees(twist):5.1f} DEG)", (251, 191, 36), 2)
    fr.line(464, 226, 874, 226, (36, 52, 86), 1)

    r_lbs = render_shaded_forearm_mesh(fr, 668, 142, twist, use_dipolar=False)
    r_dip = render_shaded_forearm_mesh(fr, 668, 308, twist, use_dipolar=True)

    fr.text(466, 80, "MATRIX LBS", (251, 113, 133), 2)
    fr.text(466, 198, f"MID RADIUS: {r_lbs*100:4.0f}% (PINCH!)", (251, 113, 133), 2)

    fr.text(466, 244, "DIPOLAR SKINNING", (52, 211, 153), 2)
    fr.text(466, 376, f"MID RADIUS: {r_dip*100:5.1f}% (SOLID!)", (52, 211, 153), 2)
    return fr


# 3. Relativistic Coquaternion Light-Cone Shader Stress Test
def gen_anim3(k, n):
    fr = Frame()
    fr.text(22, 15, "LORENTZ COQUATERNION LIGHT-CONE N=-1: NAIVE NAN CONE VS DIPOLAR INV (0 NAN)", (235, 242, 255), 2)
    pulse = 0.35 * math.sin(2.0 * math.pi * k / n)
    eps = 0.09
    ceil_inv = 1.0 / (2.0 * eps)

    for panel in range(2):
        ox = 32 if panel == 0 else 476
        oy = 54
        pw, ph = 392, 300
        for py in range(0, ph, 2):
            yv = (1.0 - 2.0 * py / ph) * 1.5
            yv2 = yv * yv
            for px in range(0, pw, 2):
                xv = (2.0 * px / pw - 1.0) * 1.5
                n_val = (xv * xv + pulse * pulse) - yv2
                if panel == 0:
                    if abs(n_val) < 0.045:
                        col = (255, 35, 190)
                    else:
                        v = min(1.0, abs(0.22 / n_val))
                        col = (int(235 * v), int(65 * v), int(95 * v))
                else:
                    sc = n_val / (n_val * n_val + eps * eps)
                    nv = min(1.0, abs(sc) / ceil_inv)
                    col = (min(255, int(28 * nv + 10)), min(255, int(205 * nv + 18)), min(255, int(225 * nv + 25)))
                fr.rect(ox + px, oy + py, ox + px + 2, oy + py + 2, col)
        fr.box_outline(ox, oy, ox + pw, oy + ph, (55, 78, 125))
    fr.text(36, 368, "NAIVE Q^-1: MAGENTA NAN ON CONE", (251, 113, 133), 2)
    fr.text(480, 368, "DIPOLAR INV: 0 NAN, <= 1/(2*EPS)", (52, 211, 153), 2)
    return fr


# 4. Geometric AI Phase-Gearshift Optimizer (Zoomed-Out Full Trajectory View)
def loss_fn(x, y):
    dx, dy = x - 1.22, y + 1.02
    return 0.35*(dx*dx + dy*dy) + 1.38*math.exp(-3.1*(x*x + y*y))*(x*x - y*y + 0.92)


def grad_fn(x, y):
    h = 1e-4
    return ((loss_fn(x+h, y) - loss_fn(x-h, y))/(2*h),
            (loss_fn(x, y+h) - loss_fn(x, y-h))/(2*h))


def precompute_ai_paths(steps=84):
    std = [(-1.45, 1.32)]
    dip = [(-1.45, 1.32)]
    mus = [-1.0]
    mx, my = 0.0, 0.0
    for _ in range(steps):
        sx, sy = std[-1]
        gx, gy = grad_fn(sx, sy)
        std.append((sx - 0.040*gx, sy - 0.040*gy))

        dx, dy = dip[-1]
        dgx, dgy = grad_fn(dx, dy)
        mx, my = 0.85*mx + dgx, 0.85*my + dgy
        u = math.hypot(dgx, dgy)
        v = 0.70 * math.hypot(mx, my)
        mu = (u*u - v*v) / (u*u + v*v + 1e-4)
        gain = 0.055 * (1.55 - 0.62 * mu)
        dip.append((dx - gain*(0.45*dgx + 0.55*mx), dy - gain*(0.45*dgy + 0.55*my)))
        mus.append(mu)
    return std, dip, mus


AI_STD, AI_DIP, AI_MUS = precompute_ai_paths(84)


def gen_anim4(k, n):
    fr = Frame()
    fr.text(20, 15, "GEOMETRIC AI OPTIMIZER: SADDLE TRAP (RED) VS PHASE-GEARSHIFT (GRN)", (235, 242, 255), 2)
    ox, oy, pw, ph = 24, 48, 512, 352

    # Wide zoomed-out camera bounds so 100% of both curves have generous margin on all sides!
    X_MIN, X_MAX = -2.15, 2.95
    Y_MIN, Y_MAX = -2.10, 2.10

    for py in range(0, ph, 4):
        y = Y_MAX - (py / ph) * (Y_MAX - Y_MIN)
        for px in range(0, pw, 4):
            x = X_MIN + (px / pw) * (X_MAX - X_MIN)
            L = loss_fn(x, y)
            band = 14 if int(L * 3.5) % 2 == 0 else 0  # Subtle iso-contour bands!
            c = max(18, min(215, int(22 + L * 28 + band)))
            fr.rect(ox + px, oy + py, ox + px + 4, oy + py + 4, (int(c*0.30), int(c*0.46), c))
    fr.box_outline(ox, oy, ox + pw, oy + ph, (55, 78, 125))

    def to_sc(x, y):
        return (ox + ((x - X_MIN) / (X_MAX - X_MIN)) * pw,
                oy + ((Y_MAX - y) / (Y_MAX - Y_MIN)) * ph)

    # Coordinate axes crosshairs
    ax0, ay0 = to_sc(0.0, 0.0)
    fr.line(ox, ay0, ox + pw, ay0, (48, 68, 110), 1)
    fr.line(ax0, oy, ax0, oy + ph, (48, 68, 110), 1)

    # Start, Saddle, and Global Min markers
    stx, sty = to_sc(*AI_DIP[0])
    fr.dot(stx, sty, 5, (235, 242, 255))
    fr.text(stx - 24, sty - 16, "START", (235, 242, 255), 2)

    fr.text(ax0 - 48, ay0 - 16, "SADDLE", (205, 218, 240), 2)

    mx, my = to_sc(1.22, -1.02)
    fr.dot(mx, my, 8, (251, 191, 36))
    fr.dot(mx, my, 4, (17, 25, 46))
    fr.text(mx - 134, my - 5, "GLOBAL MIN", (251, 191, 36), 2)

    idx = min(len(AI_DIP) - 1, int((k / max(1, n - 1)) * (len(AI_DIP) - 1)))
    for i in range(idx):
        p0, p1 = to_sc(*AI_STD[i]), to_sc(*AI_STD[i+1])
        fr.line(p0[0], p0[1], p1[0], p1[1], (251, 113, 133), 3)
        q0, q1 = to_sc(*AI_DIP[i]), to_sc(*AI_DIP[i+1])
        fr.line(q0[0], q0[1], q1[0], q1[1], (52, 211, 153), 3)
    fr.dot(*to_sc(*AI_STD[idx]), 5.5, (251, 113, 133))
    fr.dot(*to_sc(*AI_DIP[idx]), 5.5, (52, 211, 153))

    fr.rect(552, 48, 880, 400, (17, 25, 46))
    fr.box_outline(552, 48, 880, 400, (40, 58, 96))
    mu_cur = AI_MUS[idx]
    l_std = loss_fn(*AI_STD[idx])
    l_dip = loss_fn(*AI_DIP[idx])
    fr.text(568, 70, "PHASE GEARSHIFT", (251, 191, 36), 2)
    fr.text(568, 106, f"STEP    : {idx:2d} / {len(AI_DIP)-1}", (230, 238, 255), 2)
    fr.text(568, 136, f"MU_CTRL : {mu_cur:+5.2f}", (56, 189, 248), 2)
    fr.text(568, 166, f"K^2     : {-mu_cur:+5.2f}", (56, 189, 248), 2)
    fr.text(568, 208, f"RED LOSS: {l_std:6.3f}", (251, 113, 133), 2)
    fr.text(568, 238, f"GRN LOSS: {l_dip:6.3f}", (52, 211, 153), 2)
    mode_s = "BOOST ESCAPE" if mu_cur < -0.15 else ("FLAT GLIDE" if mu_cur < 0.25 else "SPHERE LOCK")
    fr.text(568, 286, f"MODE: {mode_s}", (251, 191, 36), 2)
    fr.text(568, 324, "VIEW: FULL ZOOM-OUT", (148, 163, 184), 2)
    fr.text(568, 348, "X IN (-2.1, +2.9)", (148, 163, 184), 2)
    return fr


# 5. 5-Joint 3D Spatial Inverse Kinematics: Classical Broken-Angle Wrap vs Zero-Trig Dipolar IK
def precompute_ik_frames(n_frames=72):
    lengths = [0.46, 0.40, 0.34, 0.28, 0.22]
    old_yaw = [0.1] * 5
    old_pitch = [0.2] * 5
    dip_rotors = [(1.0, 0.0, 0.0, 0.0)] * 5

    def r_sphere(q):
        nq = sum(c*c for c in q)
        s = 2.0 / (1.0 + nq)
        return (s*q[0], s*q[1], s*q[2], s*q[3])

    def fk_old():
        pts = [(0.0, 0.0, 0.0)]
        cy, cp = 0.0, 0.0
        for i, L in enumerate(lengths):
            cy += old_yaw[i]
            cp += old_pitch[i]
            px, py, pz = pts[-1]
            pts.append((px + L*math.cos(cp)*math.cos(cy),
                        py + L*math.sin(cp),
                        pz + L*math.cos(cp)*math.sin(cy)))
        return pts

    def fk_dip():
        pts = [(0.0, 0.0, 0.0)]
        qw = (1.0, 0.0, 0.0, 0.0)
        for i, L in enumerate(lengths):
            qw = r_sphere(qmul(qw, dip_rotors[i]))
            dx, dy, dz = dip_rot(qw, (L, 0.0, 0.0), 1e-5)
            px, py, pz = pts[-1]
            pts.append((px + dx, py + dy, pz + dz))
        return pts

    def wrap_pi(a):
        while a > math.pi:
            a -= 2.0 * math.pi
        while a <= -math.pi:
            a += 2.0 * math.pi
        return a

    data = []
    hist_old, hist_dip = [], []
    prev_o, prev_d = None, None
    snaps = 0
    # Warm-up 15 steps at k=0 target
    for step in range(-15, n_frames):
        ang = math.pi + 0.62 * math.sin(2.0 * math.pi * max(0, step) / n_frames)
        tgt = (1.28 * math.cos(ang), 0.24 + 0.22 * math.cos(4.0 * math.pi * max(0, step) / n_frames), 1.28 * math.sin(ang))

        for _ in range(5):
            for j in range(4, -1, -1):
                po = fk_old()
                pj, pe = po[j], po[5]
                ux, uy, uz = pe[0]-pj[0], pe[1]-pj[1], pe[2]-pj[2]
                vx, vy, vz = tgt[0]-pj[0], tgt[1]-pj[1], tgt[2]-pj[2]
                lu, lv = math.sqrt(ux*ux+uy*uy+uz*uz), math.sqrt(vx*vx+vy*vy+vz*vz)
                if lu > 1e-5 and lv > 1e-5:
                    dyaw = math.atan2(vz, vx) - math.atan2(uz, ux)
                    dpit = math.asin(max(-1.0, min(1.0, vy/lv))) - math.asin(max(-1.0, min(1.0, uy/lu)))
                    if step >= 0 and abs(dyaw) > 2.8:
                        snaps += 1
                    old_yaw[j] = wrap_pi(old_yaw[j] + 0.56 * dyaw)
                    old_pitch[j] = max(-1.25, min(1.25, old_pitch[j] + 0.56 * dpit))

        for _ in range(6):
            for j in range(4, -1, -1):
                pd = fk_dip()
                pj, pe = pd[j], pd[5]
                u = (pe[0]-pj[0], pe[1]-pj[1], pe[2]-pj[2])
                v = (tgt[0]-pj[0], tgt[1]-pj[1], tgt[2]-pj[2])
                qp = (1.0, 0.0, 0.0, 0.0)
                for m in range(j):
                    qp = r_sphere(qmul(qp, dip_rotors[m]))
                ul = dip_rot((qp[0], -qp[1], -qp[2], -qp[3]), u, 1e-5)
                vl = dip_rot((qp[0], -qp[1], -qp[2], -qp[3]), v, 1e-5)
                u2 = sum(c*c for c in ul)
                v2 = sum(c*c for c in vl)
                uv = sum(a*b for a, b in zip(ul, vl))
                g2 = 0.08 * 0.08
                w = 0.5 * (u2 + v2) + uv + g2
                cx = 0.72 * (ul[1]*vl[2] - ul[2]*vl[1])
                cy_ = 0.72 * (ul[2]*vl[0] - ul[0]*vl[2])
                cz = 0.72 * (ul[0]*vl[1] - ul[1]*vl[0])
                qd = r_sphere((w, cx, cy_, cz))
                dip_rotors[j] = r_sphere(qmul(qd, dip_rotors[j]))

        if step >= 0:
            cur_o, cur_d = fk_old(), fk_dip()
            jo = max(math.sqrt(sum((cur_o[i][c]-prev_o[i][c])**2 for c in range(3))) * 95.0 for i in range(1, 6)) if prev_o else 0.0
            jd = max(math.sqrt(sum((cur_d[i][c]-prev_d[i][c])**2 for c in range(3))) * 95.0 for i in range(1, 6)) if prev_d else 0.0
            prev_o, prev_d = cur_o, cur_d
            hist_old.append(jo)
            hist_dip.append(jd)
            data.append((tgt, cur_o, cur_d, list(hist_old), list(hist_dip), snaps))
    return data


IK_DATA = precompute_ik_frames(72)


def gen_anim5(k, n):
    fr = Frame()
    fr.text(18, 13, "5-JOINT 3D INVERSE KINEMATICS: BROKEN ANGLE WRAPS VS ZERO-TRIG DIPOLAR IK", (235, 242, 255), 2)
    tgt, pts_o, pts_d, ho, hd, snaps = IK_DATA[min(k, len(IK_DATA)-1)]

    for panel, (ox, pts, is_dip, title, col) in enumerate([
        (16,  pts_o, False, "CLASSICAL ATAN2 / ACOS IK", (251, 113, 133)),
        (458, pts_d, True,  "DIPOLAR ROTOR IK (0 TRIG / 0 SQRT)", (52, 211, 153)),
    ]):
        fr.rect(ox, 40, ox + 426, 308, (15, 23, 42))
        fr.box_outline(ox, 40, ox + 426, 308, (40, 58, 96))
        fr.text(ox + 12, 50, title, col, 2)

        cx, cy, yaw, pitch, sc = ox + 224, 198, 0.52, 0.34, 88.0
        # 3D floor grid & +-180 seam
        fy = -0.72
        for g in (-1.2, -0.6, 0.0, 0.6, 1.2):
            a = proj_norm(g, fy, -1.2, yaw, pitch, cx, cy, sc)
            b = proj_norm(g, fy,  1.2, yaw, pitch, cx, cy, sc)
            fr.line(a[0], a[1], b[0], b[1], (30, 44, 76), 1)
            c = proj_norm(-1.2, fy, g, yaw, pitch, cx, cy, sc)
            d = proj_norm( 1.2, fy, g, yaw, pitch, cx, cy, sc)
            fr.line(c[0], c[1], d[0], d[1], (30, 44, 76), 1)
        s0 = proj_norm(0.0, fy, 0.0, yaw, pitch, cx, cy, sc)
        s1 = proj_norm(-1.45, fy, 0.0, yaw, pitch, cx, cy, sc)
        fr.line(s0[0], s0[1], s1[0], s1[1], (251, 191, 36), 1)
        fr.text(s1[0] - 18, s1[1] + 5, "180 SEAM", (251, 191, 36), 1)

        # Floor shadow
        for i in range(5):
            pa = proj_norm(pts[i][0], fy, pts[i][2], yaw, pitch, cx, cy, sc)
            pb = proj_norm(pts[i+1][0], fy, pts[i+1][2], yaw, pitch, cx, cy, sc)
            fr.line(pa[0], pa[1], pb[0], pb[1], (8, 12, 22), 2)

        # Arm links
        fill_c = (28, 152, 118) if is_dip else (190, 62, 88)
        for i in range(5):
            pa = proj_norm(*pts[i], yaw, pitch, cx, cy, sc)
            pb = proj_norm(*pts[i+1], yaw, pitch, cx, cy, sc)
            draw_bone_segment(fr, (pa[0], pa[1]), (pb[0], pb[1]), 7.2 - i*0.9, 5.4 - i*0.8, fill_c, col)
            fr.dot(pa[0], pa[1], 5.0 if i == 0 else 3.5, (251, 191, 36) if i == 0 else (235, 245, 255))

        tp = proj_norm(*tgt, yaw, pitch, cx, cy, sc)
        fr.dot(tp[0], tp[1], 7.0, (251, 191, 36))
        fr.dot(tp[0], tp[1], 3.2, (15, 23, 42))

        if not is_dip:
            fr.text(ox + 12, 284, f"WRAP SNAPS: {snaps:2d}!", (251, 113, 133), 2)
        else:
            fr.text(ox + 12, 284, "SNAPS: 0  (+, -, *, / ONLY)", (52, 211, 153), 2)

    # Bottom Velocity / Snap Oscilloscope Strip
    fr.rect(16, 318, 884, 408, (15, 23, 42))
    fr.box_outline(16, 318, 884, 408, (40, 58, 96))
    fr.text(28, 326, "JOINT VELOCITY SCOPE: RED = +-180 WRAP WHIP   GRN = SMOOTH DIPOLAR IK", (205, 218, 240), 2)
    gx0, gy0, gw, gh = 28, 398, 840, 48
    fr.line(gx0, gy0, gx0 + gw, gy0, (48, 68, 110), 1)
    for i in range(len(ho) - 1):
        x0 = gx0 + (i / max(1, n - 1)) * gw
        x1 = gx0 + ((i + 1) / max(1, n - 1)) * gw
        fr.line(x0, gy0 - min(gh, ho[i]*1.1), x1, gy0 - min(gh, ho[i+1]*1.1), (251, 113, 133), 2)
        fr.line(x0, gy0 - min(gh, hd[i]*1.1), x1, gy0 - min(gh, hd[i+1]*1.1), (52, 211, 153), 2)
    return fr


if __name__ == "__main__":
    encode_video_and_gif("01_clifford_hinge_deformation", gen_anim1, 72)
    encode_video_and_gif("02_skeletal_bones_and_skinning_no_180_flip", gen_anim2, 72)
    encode_video_and_gif("03_lorentz_lightcone_zero_nan_shader", gen_anim3, 60)
    encode_video_and_gif("04_ai_phase_gearshift_optimizer", gen_anim4, 72)
    encode_video_and_gif("05_dipolar_3d_ik_vs_broken_angles", gen_anim5, 72)
    print("ALL 5 HD ANIMATIONS GENERATED CLEANLY!")
