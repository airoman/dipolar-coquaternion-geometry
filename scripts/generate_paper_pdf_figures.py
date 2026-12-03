#!/usr/bin/env python3
"""
Zero-Dependency Pure-Python Vector PDF 1.4 + SVG Figure Generator for Paper 08.
Generates 3 crisp vector PDFs (with Base-14 Helvetica/Helvetica-Bold fonts for
100% TeXLive pdflatex \\includegraphics compatibility) plus matching SVGs:
  - papers/figures/fig1_phase_modulated_clifford_hinge.{pdf,svg}
  - papers/figures/fig2_dipolar_zero_trig_ik_and_skinning.{pdf,svg}
  - papers/figures/fig3_icosian_shells_and_100k_benchmarks.{pdf,svg}
"""

import math
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "papers", "figures")
os.makedirs(OUT_DIR, exist_ok=True)


def hex_rgb(h):
    h = h.lstrip("#")
    return int(h[0:2], 16) / 255.0, int(h[2:4], 16) / 255.0, int(h[4:6], 16) / 255.0


def pdf_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


class VectorCanvas:
    """Simultaneous PDF 1.4 (top-left origin mapped to PDF bottom-left) + SVG builder."""

    def __init__(self, width: float, height: float):
        self.w = float(width)
        self.h = float(height)
        self.pdf_ops = []
        self.svg_ops = [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w:.0f} {self.h:.0f}" width="{self.w:.0f}" height="{self.h:.0f}">',
            f'<rect width="100%" height="100%" fill="#ffffff"/>',
        ]
        # White background in PDF
        self.rect(0, 0, self.w, self.h, fill="#ffffff", stroke=None)

    def _py(self, y: float) -> float:
        return self.h - y

    def rect(self, x, y, w, h, fill=None, stroke=None, lw=1.0):
        self.pdf_ops.append("q")
        if fill:
            r, g, b = hex_rgb(fill)
            self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} rg")
        if stroke:
            r, g, b = hex_rgb(stroke)
            self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w")
        py = self._py(y + h)
        op = "B" if (fill and stroke) else ("f" if fill else "S")
        self.pdf_ops.append(f"{x:.2f} {py:.2f} {w:.2f} {h:.2f} re {op}")
        self.pdf_ops.append("Q")

        f_attr = f'fill="{fill}"' if fill else 'fill="none"'
        s_attr = f'stroke="{stroke}" stroke-width="{lw:.2f}"' if stroke else ""
        self.svg_ops.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" {f_attr} {s_attr}/>')

    def line(self, x1, y1, x2, y2, stroke="#000000", lw=1.0, dash=None):
        r, g, b = hex_rgb(stroke)
        self.pdf_ops.append("q")
        self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w")
        if dash:
            d_str = " ".join(f"{v:.1f}" for v in dash)
            self.pdf_ops.append(f"[{d_str}] 0 d")
        self.pdf_ops.append(f"{x1:.2f} {self._py(y1):.2f} m {x2:.2f} {self._py(y2):.2f} l S")
        self.pdf_ops.append("Q")

        d_svg = f' stroke-dasharray="{",".join(str(v) for v in dash)}"' if dash else ""
        self.svg_ops.append(
            f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" stroke="{stroke}" stroke-width="{lw:.2f}"{d_svg}/>'
        )

    def polyline(self, pts, stroke="#000000", lw=1.5, dash=None, clip_rect=None):
        if len(pts) < 2:
            return
        r, g, b = hex_rgb(stroke)
        self.pdf_ops.append("q")
        if clip_rect:
            cx, cy, cw, ch = clip_rect
            self.pdf_ops.append(f"{cx:.2f} {self._py(cy + ch):.2f} {cw:.2f} {ch:.2f} re W n")
        self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w 1 J 1 j")
        if dash:
            d_str = " ".join(f"{v:.1f}" for v in dash)
            self.pdf_ops.append(f"[{d_str}] 0 d")
        x0, y0 = pts[0]
        segs = [f"{x0:.2f} {self._py(y0):.2f} m"]
        for x, y in pts[1:]:
            segs.append(f"{x:.2f} {self._py(y):.2f} l")
        segs.append("S")
        self.pdf_ops.append(" ".join(segs))
        self.pdf_ops.append("Q")

        d_svg = f' stroke-dasharray="{",".join(str(v) for v in dash)}"' if dash else ""
        p_str = " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        self.svg_ops.append(
            f'<polyline points="{p_str}" fill="none" stroke="{stroke}" stroke-width="{lw:.2f}" stroke-linecap="round" stroke-linejoin="round"{d_svg}/>'
        )

    def circle(self, cx, cy, rad, fill="#000000", stroke=None, lw=1.0):
        k = 0.55228475 * rad
        py = self._py(cy)
        self.pdf_ops.append("q")
        if fill:
            r, g, b = hex_rgb(fill)
            self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} rg")
        if stroke:
            r, g, b = hex_rgb(stroke)
            self.pdf_ops.append(f"{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w")
        op = "B" if (fill and stroke) else ("f" if fill else "S")
        self.pdf_ops.append(
            f"{cx + rad:.2f} {py:.2f} m "
            f"{cx + rad:.2f} {py + k:.2f} {cx + k:.2f} {py + rad:.2f} {cx:.2f} {py + rad:.2f} c "
            f"{cx - k:.2f} {py + rad:.2f} {cx - rad:.2f} {py + k:.2f} {cx - rad:.2f} {py:.2f} c "
            f"{cx - rad:.2f} {py - k:.2f} {cx - k:.2f} {py - rad:.2f} {cx:.2f} {py - rad:.2f} c "
            f"{cx + k:.2f} {py - rad:.2f} {cx + rad:.2f} {py - k:.2f} {cx + rad:.2f} {py:.2f} c {op}"
        )
        self.pdf_ops.append("Q")
        f_attr = f'fill="{fill}"' if fill else 'fill="none"'
        s_attr = f'stroke="{stroke}" stroke-width="{lw:.2f}"' if stroke else ""
        self.svg_ops.append(f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{rad:.2f}" {f_attr} {s_attr}/>')

    def text(self, x, y, s, size=9.0, color="#0f172a", bold=False, align="left"):
        r, g, b = hex_rgb(color)
        font = "/F2" if bold else "/F1"
        est_w = len(s) * size * (0.54 if bold else 0.50)
        tx = x
        if align == "center":
            tx = x - est_w * 0.5
        elif align == "right":
            tx = x - est_w
        self.pdf_ops.append("q")
        self.pdf_ops.append(f"BT {font} {size:.1f} Tf {r:.3f} {g:.3f} {b:.3f} rg {tx:.2f} {self._py(y):.2f} Td ({pdf_escape(s)}) Tj ET")
        self.pdf_ops.append("Q")

        anchor = {"left": "start", "center": "middle", "right": "end"}[align]
        fw = "bold" if bold else "normal"
        s_esc = s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        self.svg_ops.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-family="Helvetica, Arial, sans-serif" font-size="{size:.1f}" '
            f'font-weight="{fw}" fill="{color}" text-anchor="{anchor}">{s_esc}</text>'
        )

    def save(self, base_path_no_ext: str):
        # Save SVG
        svg_str = "\n".join(self.svg_ops + ["</svg>\n"])
        with open(base_path_no_ext + ".svg", "w", encoding="utf-8") as f:
            f.write(svg_str)

        # Build minimal valid PDF 1.4 with Base-14 Helvetica + Helvetica-Bold
        stream_bytes = ("\n".join(self.pdf_ops) + "\n").encode("latin-1", errors="replace")
        objs = []
        objs.append(b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n")
        objs.append(b"2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n")
        objs.append(
            f"3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {self.w:.2f} {self.h:.2f}] "
            f"/Resources << /Font << /F1 4 0 R /F2 5 0 R >> >> /Contents 6 0 R >>\nendobj\n".encode("ascii")
        )
        objs.append(b"4 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>\nendobj\n")
        objs.append(b"5 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>\nendobj\n")
        objs.append(
            f"6 0 obj\n<< /Length {len(stream_bytes)} >>\nstream\n".encode("ascii")
            + stream_bytes
            + b"endstream\nendobj\n"
        )

        out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
        offsets = [0]
        for o in objs:
            offsets.append(len(out))
            out.extend(o)
        xref_pos = len(out)
        out.extend(f"xref\n0 {len(offsets)}\n0000000000 65535 f \n".encode("ascii"))
        for off in offsets[1:]:
            out.extend(f"{off:010d} 00000 n \n".encode("ascii"))
        out.extend(
            f"trailer\n<< /Size {len(offsets)} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode("ascii")
        )
        with open(base_path_no_ext + ".pdf", "wb") as f:
            f.write(out)


def draw_axes_box(c: VectorCanvas, px, py, pw, ph, title, xlabel, ylabel, xticks, yticks, xmin, xmax, ymin, ymax):
    c.rect(px, py, pw, ph, fill="#f8fafc", stroke="#cbd5e1", lw=0.9)
    c.text(px + pw * 0.5, py - 8, title, size=9.2, bold=True, align="center", color="#0f172a")
    c.text(px + pw * 0.5, py + ph + 24, xlabel, size=8.2, align="center", color="#334155")
    c.text(px - 22, py - 8, ylabel, size=7.8, align="left", color="#475569")

    def mx(v):
        return px + (v - xmin) / (xmax - xmin) * pw

    def my(v):
        return py + ph - (v - ymin) / (ymax - ymin) * ph

    for xv, xlab in xticks:
        xx = mx(xv)
        c.line(xx, py, xx, py + ph, stroke="#e2e8f0", lw=0.6)
        c.line(xx, py + ph, xx, py + ph + 3, stroke="#475569", lw=0.8)
        c.text(xx, py + ph + 12, xlab, size=7.5, align="center", color="#334155")

    for yv, ylab in yticks:
        yy = my(yv)
        c.line(px, yy, px + pw, yy, stroke="#e2e8f0", lw=0.6)
        c.line(px - 3, yy, px, yy, stroke="#475569", lw=0.8)
        c.text(px - 5, yy + 3, ylab, size=7.5, align="right", color="#334155")

    c.rect(px, py, pw, ph, fill=None, stroke="#475569", lw=0.9)
    return mx, my


def build_fig1():
    c = VectorCanvas(780, 235)

    # Panel (a)
    px, py, pw, ph = 38, 28, 205, 165
    mx, my = draw_axes_box(
        c, px, py, pw, ph,
        "(a) Universal Clifford Hinge on S3",
        "Deformation Angle theta (deg), mu = cos(theta)",
        "N_mu(q)",
        [(0, "0"), (45, "45"), (90, "90"), (135, "135"), (180, "180")],
        [(-1.0, "-1.0"), (-0.5, "-0.5"), (0.0, "0.0"), (0.5, "0.5"), (1.0, "1.0")],
        0.0, 180.0, -1.1, 1.15
    )
    c.line(px, my(0.0), px + pw, my(0.0), stroke="#94a3b8", lw=0.8)
    c.line(mx(90.0), py, mx(90.0), py + ph, stroke="#94a3b8", lw=0.8, dash=[3, 3])
    pts_c = [(mx(d), my(1.0)) for d in range(0, 181, 3)]
    pts_m = [(mx(d), my(0.75 + 0.25 * math.cos(math.radians(d)))) for d in range(0, 181, 3)]
    pts_h = [(mx(d), my(math.cos(math.radians(d) * 0.5) ** 2)) for d in range(0, 181, 2)]
    pts_p = [(mx(d), my(math.cos(math.radians(d)))) for d in range(0, 181, 2)]
    c.polyline(pts_c, stroke="#2563eb", lw=1.4, dash=[4, 3])
    c.polyline(pts_m, stroke="#0d9488", lw=1.4, dash=[2, 2])
    c.polyline(pts_p, stroke="#7c3aed", lw=1.5, dash=[5, 2])
    c.polyline(pts_h, stroke="#dc2626", lw=2.3)
    c.circle(mx(180.0), my(0.0), 3.2, fill="#dc2626")
    # Legend
    c.rect(px + 6, py + ph - 52, 134, 46, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.line(px + 10, py + ph - 42, px + 24, py + ph - 42, stroke="#dc2626", lw=2.2)
    c.text(px + 28, py + ph - 39, "T2 Hinge: cos^2(theta/2)", size=7.0, bold=True, color="#b91c1c")
    c.line(px + 10, py + ph - 30, px + 24, py + ph - 30, stroke="#2563eb", lw=1.4, dash=[3, 2])
    c.text(px + 28, py + ph - 27, "Complex (r_wx^2=1)", size=7.0)
    c.line(px + 10, py + ph - 18, px + 24, py + ph - 18, stroke="#7c3aed", lw=1.4, dash=[4, 2])
    c.text(px + 28, py + ph - 15, "Pure j,k (N_mu = mu)", size=7.0)

    # Panel (b)
    px2, py2, pw2, ph2 = 292, 28, 205, 165
    mx2, my2 = draw_axes_box(
        c, px2, py2, pw2, ph2,
        "(b) Light-Cone Regularizer (eps=0.12)",
        "Quadratic Norm N_mu(q)",
        "Scale",
        [(-1.0, "-1.0"), (-0.5, "-0.5"), (0.0, "0.0"), (0.5, "0.5"), (1.0, "1.0")],
        [(-5.0, "-5"), (-2.5, "-2.5"), (0.0, "0"), (2.5, "2.5"), (5.0, "5")],
        -1.15, 1.15, -5.8, 5.8
    )
    c.line(px2, my2(0.0), px2 + pw2, my2(0.0), stroke="#94a3b8", lw=0.8)
    c.line(mx2(0.0), py2, mx2(0.0), py2 + ph2, stroke="#dc2626", lw=0.8, dash=[2, 2])
    eps = 0.12
    cl_neg = [(mx2(v), my2(1.0 / v)) for v in [ -1.1 + 0.02 * k for k in range(46) ]]
    cl_pos = [(mx2(v), my2(1.0 / v)) for v in [ 0.18 + 0.02 * k for k in range(49) ]]
    reg_pts = [(mx2(v), my2(v / (v * v + eps * eps))) for v in [ -1.14 + 0.015 * k for k in range(153) ]]
    res_pts = [(mx2(v), my2(3.5 * (eps * eps) / (v * v + eps * eps))) for v in [ -1.14 + 0.015 * k for k in range(153) ]]
    c.polyline(cl_neg, stroke="#94a3b8", lw=1.3, dash=[3, 3], clip_rect=(px2, py2, pw2, ph2))
    c.polyline(cl_pos, stroke="#94a3b8", lw=1.3, dash=[3, 3], clip_rect=(px2, py2, pw2, ph2))
    c.polyline(res_pts, stroke="#ea580c", lw=1.6, clip_rect=(px2, py2, pw2, ph2))
    c.polyline(reg_pts, stroke="#0284c7", lw=2.2, clip_rect=(px2, py2, pw2, ph2))
    c.rect(px2 + 6, py2 + 6, 144, 44, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.line(px2 + 10, py2 + 16, px2 + 24, py2 + 16, stroke="#0284c7", lw=2.1)
    c.text(px2 + 28, py2 + 19, "Dipolar N/(N^2+eps^2)", size=7.0, bold=True, color="#0369a1")
    c.line(px2 + 10, py2 + 28, px2 + 24, py2 + 28, stroke="#ea580c", lw=1.5)
    c.text(px2 + 28, py2 + 31, "3.5x Tikhonov Residual", size=7.0)
    c.line(px2 + 10, py2 + 40, px2 + 24, py2 + 40, stroke="#94a3b8", lw=1.3, dash=[3, 2])
    c.text(px2 + 28, py2 + 43, "Classical 1/N (pole)", size=7.0)

    # Panel (c)
    px3, py3, pw3, ph3 = 546, 28, 205, 165
    mx3, my3 = draw_axes_box(
        c, px3, py3, pw3, ph3,
        "(c) Parametric Hopf Base: h1^2 + mu*r^2 = 1",
        "Longitudinal Coordinate h1(mu, q)",
        "r_perp",
        [(-2.0, "-2"), (-1.0, "-1"), (0.0, "0"), (1.0, "1"), (2.0, "2")],
        [(-2.0, "-2"), (-1.0, "-1"), (0.0, "0"), (1.0, "1"), (2.0, "2")],
        -2.2, 2.2, -2.2, 2.2
    )
    c.line(mx3(-2.1), my3(-2.1), mx3(2.1), my3(2.1), stroke="#94a3b8", lw=0.9, dash=[2, 2])
    c.line(mx3(-2.1), my3(2.1), mx3(2.1), my3(-2.1), stroke="#94a3b8", lw=0.9, dash=[2, 2])
    sph = [(mx3(math.cos(2 * math.pi * k / 90)), my3(math.sin(2 * math.pi * k / 90))) for k in range(91)]
    c.polyline(sph, stroke="#2563eb", lw=2.1)
    c.line(mx3(1.0), my3(-2.1), mx3(1.0), my3(2.1), stroke="#0d9488", lw=1.7, dash=[4, 3])
    c.line(mx3(-1.0), my3(-2.1), mx3(-1.0), my3(2.1), stroke="#0d9488", lw=1.7, dash=[4, 3])
    hyp_r = [(mx3(math.cosh(-1.42 + 0.04 * k)), my3(math.sinh(-1.42 + 0.04 * k))) for k in range(72)]
    hyp_l = [(mx3(-math.cosh(-1.42 + 0.04 * k)), my3(math.sinh(-1.42 + 0.04 * k))) for k in range(72)]
    c.polyline(hyp_r, stroke="#dc2626", lw=2.1, clip_rect=(px3, py3, pw3, ph3))
    c.polyline(hyp_l, stroke="#dc2626", lw=2.1, clip_rect=(px3, py3, pw3, ph3))
    c.rect(px3 + 34, py3 + ph3 - 44, 138, 38, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.text(px3 + 103, py3 + ph3 - 33, "Blue: S2 (mu=+1)", size=6.9, align="center", color="#1d4ed8")
    c.text(px3 + 103, py3 + ph3 - 22, "Teal: Cylinder (mu=0)", size=6.9, align="center", color="#0f766e")
    c.text(px3 + 103, py3 + ph3 - 11, "Red: AdS Hyperboloid (mu=-1)", size=6.9, align="center", color="#b91c1c")

    c.save(os.path.join(OUT_DIR, "fig1_phase_modulated_clifford_hinge"))


def build_fig2():
    c = VectorCanvas(780, 235)

    # Panel (a): 180-deg Antipodal Fold-Back
    px, py, pw, ph = 38, 28, 205, 165
    mx, my = draw_axes_box(
        c, px, py, pw, ph,
        "(a) Antipodal 180-deg Fold-Back",
        "Target Azimuth Angle (deg)",
        "Value",
        [(150, "150"), (165, "165"), (180, "180"), (195, "195"), (210, "210")],
        [(0.0, "0.0"), (1.0, "1.0"), (2.0, "2.0"), (3.0, "3.0"), (4.0, "4.0")],
        150.0, 210.0, -0.1, 5.2
    )
    c.line(mx(180.0), py, mx(180.0), py + ph, stroke="#94a3b8", lw=0.8, dash=[2, 2])
    euler_pts, w_pts, tau_pts = [], [], []
    prev_y = math.degrees(math.atan2(math.sin(math.radians(150.0)), math.cos(math.radians(150.0))))
    gamma = 0.18
    for k in range(121):
        a = 150.0 + 0.5 * k
        rad = math.radians(a)
        cur_y = math.degrees(math.atan2(math.sin(rad), math.cos(rad)))
        jump = abs(cur_y - prev_y) / 105.0
        prev_y = cur_y
        wd = 0.5 * ((1.0 + math.cos(rad)) ** 2 + math.sin(rad) ** 2) + gamma ** 2
        tm = math.sqrt((0.75 * math.sin(rad)) ** 2 + (0.14 * (1.0 - math.cos(rad))) ** 2) / wd
        euler_pts.append((mx(a), my(jump)))
        w_pts.append((mx(a), my(wd * 8.0)))
        tau_pts.append((mx(a), my(min(tm, 3.4))))
    c.polyline(euler_pts, stroke="#dc2626", lw=2.0, clip_rect=(px, py, pw, ph))
    c.polyline(w_pts, stroke="#2563eb", lw=2.0, clip_rect=(px, py, pw, ph))
    c.polyline(tau_pts, stroke="#059669", lw=2.0, dash=[4, 2], clip_rect=(px, py, pw, ph))
    c.rect(px + 6, py + 6, 152, 44, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.text(px + 12, py + 18, "Red: Euler atan2 360-deg whip", size=6.9, bold=True, color="#b91c1c")
    c.text(px + 12, py + 30, "Blue: 8*w_Delta >= 8*gamma^2 > 0", size=6.9, color="#1d4ed8")
    c.text(px + 12, py + 42, "Green: Smooth Cayley ||tau||", size=6.9, color="#047857")

    # Panel (b): Out-of-reach auto-damping
    px2, py2, pw2, ph2 = 292, 28, 205, 165
    mx2, my2 = draw_axes_box(
        c, px2, py2, pw2, ph2,
        "(b) Out-of-Reach Auto-Damping",
        "Target Distance Ratio ||v|| / ||u||",
        "Step (deg)",
        [(0, "0"), (2, "2"), (4, "4"), (6, "6"), (8, "8")],
        [(0, "0"), (20, "20"), (40, "40"), (60, "60"), (80, "80")],
        0.0, 8.0, 0.0, 96.0
    )
    c.line(mx2(1.0), py2, mx2(1.0), py2 + ph2, stroke="#059669", lw=0.9, dash=[2, 2])
    melax_pts = [(mx2(0.05 + 0.1 * k), my2(45.0)) for k in range(80)]
    dip_pts = []
    for k in range(160):
        r = 0.05 + 0.05 * k
        wd = 0.5 * (1.0 + r * r) + 0.04
        ang = math.degrees(2.0 * math.atan((0.75 * r) / wd))
        dip_pts.append((mx2(r), my2(ang)))
    c.polyline(melax_pts, stroke="#94a3b8", lw=1.8, dash=[4, 3])
    c.polyline(dip_pts, stroke="#0284c7", lw=2.3)
    c.rect(px2 + 28, py2 + 6, 170, 34, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.text(px2 + 34, py2 + 18, "Gray: Melax (constant far step -> jitter)", size=6.8, color="#475569")
    c.text(px2 + 34, py2 + 31, "Blue: Dipolar Rotor (1/||v|| LM damping)", size=6.8, bold=True, color="#0369a1")

    # Panel (c): Twist Cross-Section Preservation
    px3, py3, pw3, ph3 = 546, 28, 205, 165
    mx3, my3 = draw_axes_box(
        c, px3, py3, pw3, ph3,
        "(c) Mid-Forearm Twist Radius (%)",
        "Bone Twist Angle (deg)",
        "Radius (%)",
        [(0, "0"), (45, "45"), (90, "90"), (135, "135"), (180, "180")],
        [(0, "0"), (25, "25"), (50, "50"), (75, "75"), (100, "100")],
        0.0, 180.0, 0.0, 112.0
    )
    lbs = [(mx3(2 * k), my3(100.0 * abs(math.cos(math.radians(k))))) for k in range(91)]
    dip = [(mx3(2 * k), my3(100.0)) for k in range(91)]
    c.polyline(lbs, stroke="#dc2626", lw=2.1, dash=[4, 2])
    c.polyline(dip, stroke="#059669", lw=2.5)
    c.rect(px3 + 8, py3 + ph3 - 38, 166, 32, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.text(px3 + 14, py3 + ph3 - 25, "Green: Dipolar Skinning (100%, 0 sqrt)", size=6.9, bold=True, color="#047857")
    c.text(px3 + 14, py3 + ph3 - 13, "Red: Matrix LBS (0% at 180-deg twist)", size=6.9, color="#b91c1c")

    c.save(os.path.join(OUT_DIR, "fig2_dipolar_zero_trig_ik_and_skinning"))


def build_fig3():
    c = VectorCanvas(780, 235)

    # Panel (a): 120 Icosians Shell Stratification
    px, py, pw, ph = 42, 28, 320, 165
    mx, my = draw_axes_box(
        c, px, py, pw, ph,
        "(a) Exact N_{-1} Stratification of 120 Icosians (2I in S3)",
        "Coquaternionic Norm Shell N_{-1}(q)",
        "Count",
        [(i, lbl) for i, lbl in enumerate(["-1", "-phi/2", "-1/2", "-1/2phi", "0 (T2)", "+1/2phi", "+1/2", "+phi/2", "+1"])],
        [(0, "0"), (5, "5"), (10, "10"), (15, "15"), (20, "20")],
        -0.6, 8.6, 0.0, 20.0
    )
    counts = [4, 16, 16, 16, 16, 16, 16, 16, 4]
    cols = ["#7c3aed", "#2563eb", "#0284c7", "#0d9488", "#dc2626", "#0d9488", "#0284c7", "#2563eb", "#7c3aed"]
    bw = (pw / 9.2) * 0.62
    for i, (cnt, col) in enumerate(zip(counts, cols)):
        cx = mx(i)
        top = my(cnt)
        bot = my(0.0)
        c.rect(cx - bw * 0.5, top, bw, bot - top, fill=col, stroke="#1e293b", lw=0.7)
        c.text(cx, top - 4, str(cnt), size=7.8, bold=True, align="center", color="#0f172a")

    # Panel (b): C++17/OpenMP 100k-Skeleton Benchmarks (15-trial median, Ryzen 7 7700X)
    px2, py2, pw2, ph2 = 428, 28, 316, 165
    mx2, my2 = draw_axes_box(
        c, px2, py2, pw2, ph2,
        "(b) C++17/OpenMP Median Throughput (15 Trials, 16T)",
        "Workload (Ryzen 7 7700X, GCC 15.2 -O3 -march=native)",
        "M ops/s",
        [(0.5, "6.4M Blends"), (1.5, "2.0M 3D IK"), (2.5, "4.0M Skinning")],
        [(0, "0"), (300, "300"), (600, "600"), (900, "900"), (1200, "1200")],
        0.0, 3.0, 0.0, 1320.0
    )
    bw2 = 30.0
    # Group 1: Pose Blends (422 vs 806 -> 1.91x vs SLERP)
    g1x = mx2(0.5)
    c.rect(g1x - bw2 - 2, my2(422), bw2, my2(0) - my2(422), fill="#94a3b8", stroke="#1e293b", lw=0.8)
    c.text(g1x - bw2 * 0.5 - 2, my2(422) - 4, "422", size=7.0, align="center", color="#334155")
    c.rect(g1x + 2, my2(806), bw2, my2(0) - my2(806), fill="#059669", stroke="#1e293b", lw=0.8)
    c.text(g1x + bw2 * 0.5 + 2, my2(806) - 4, "806 (1.91x)", size=6.9, bold=True, align="center", color="#065f46")

    # Group 2: 3D IK (809 vs 1063 -> 1.31x vs Melax)
    g2x = mx2(1.5)
    c.rect(g2x - bw2 - 2, my2(809), bw2, my2(0) - my2(809), fill="#94a3b8", stroke="#1e293b", lw=0.8)
    c.text(g2x - bw2 * 0.5 - 2, my2(809) - 4, "809", size=7.0, align="center", color="#334155")
    c.rect(g2x + 2, my2(1063), bw2, my2(0) - my2(1063), fill="#059669", stroke="#1e293b", lw=0.8)
    c.text(g2x + bw2 * 0.5 + 2, my2(1063) - 4, "1063 (1.31x)", size=6.9, bold=True, align="center", color="#065f46")

    # Group 3: 4-Bone Skinning (593 vs 791 -> 1.33x iso-functional vs NLERP-sqrt)
    g3x = mx2(2.5)
    c.rect(g3x - bw2 - 2, my2(593), bw2, my2(0) - my2(593), fill="#94a3b8", stroke="#1e293b", lw=0.8)
    c.text(g3x - bw2 * 0.5 - 2, my2(593) - 4, "593", size=7.0, align="center", color="#334155")
    c.rect(g3x + 2, my2(791), bw2, my2(0) - my2(791), fill="#059669", stroke="#1e293b", lw=0.8)
    c.text(g3x + bw2 * 0.5 + 2, my2(791) - 4, "791 (1.33x)", size=6.9, bold=True, align="center", color="#065f46")

    c.rect(px2 + 8, py2 + 6, 198, 30, fill="#ffffff", stroke="#cbd5e1", lw=0.6)
    c.rect(px2 + 13, py2 + 12, 9, 6, fill="#94a3b8", stroke="#1e293b", lw=0.5)
    c.text(px2 + 26, py2 + 17, "Baseline (SLERP / Melax / NLERP-sqrt)", size=6.7)
    c.rect(px2 + 13, py2 + 23, 9, 6, fill="#059669", stroke="#1e293b", lw=0.5)
    c.text(px2 + 26, py2 + 28, "Dipolar Zero-Trig Rational (0 sqrt, 0 if)", size=6.7, bold=True, color="#065f46")

    c.save(os.path.join(OUT_DIR, "fig3_icosian_shells_and_100k_benchmarks"))


if __name__ == "__main__":
    build_fig1()
    build_fig2()
    build_fig3()
    print("Generated 3 vector PDF + SVG figure pairs in:", OUT_DIR)
