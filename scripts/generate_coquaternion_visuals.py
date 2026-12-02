#!/usr/bin/env python3
"""
Pure-Python Vector SVG Generator for Phase-Modulated Coquaternion Geometry (0 dependencies).
Generates:
  1. figures/fig1_phase_modulated_clifford_hinge.svg
  2. figures/fig2_branchless_rotor_and_icosian_shells.svg
"""
import math
import os


def build_fig1(out_path: str):
    w, h = 960, 400
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        '<rect width="100%" height="100%" fill="#0b1020"/>',
        '<text x="480" y="30" fill="#f8fafc" font-family="Segoe UI, sans-serif" font-size="17" font-weight="bold" text-anchor="middle">'
        'Phase-Modulated Algebra H(μ), μ = cos θ: Continuous Deformation Around the Invariant Clifford Torus T²</text>',
    ]
    panels = [
        (170, 1.0, "θ = 0°  (μ = +1, j²=k²=−1)", "Hamilton Quaternions H · Sphere S³", "#38bdf8"),
        (480, 0.0, "θ = 90° (μ =  0, j²=k²= 0)", "Semi-Quaternions H₀ · Cylinder SE(2)", "#a78bfa"),
        (790, -1.0, "θ = 180° (μ = −1, j²=k²=+1)", "Split Coquaternions H̃ · Hyperboloid AdS₃", "#fb7185"),
    ]
    cy = 215
    scale = 68
    for cx, mu, title, sub, col in panels:
        lines.append(f'<rect x="{cx-140}" y="52" width="280" height="320" rx="10" fill="#131b33" stroke="#24325c"/>')
        lines.append(f'<text x="{cx}" y="78" fill="{col}" font-family="Segoe UI, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">{title}</text>')
        lines.append(f'<text x="{cx}" y="96" fill="#93a4cc" font-family="Segoe UI, sans-serif" font-size="11" text-anchor="middle">{sub}</text>')
        for u_idx in range(-5, 6):
            u = u_idx * 0.22
            r2 = 1.0 - mu * u * u
            if r2 <= 0.01:
                continue
            rad = math.sqrt(r2)
            pts = []
            for k in range(49):
                a = 2 * math.pi * k / 48.0
                x = rad * math.cos(a)
                z = rad * math.sin(a)
                px = cx + x * scale
                py = cy - (u * 0.88 + z * 0.32) * scale
                pts.append(f"{px:.1f},{py:.1f}")
            lines.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-opacity="0.45" stroke-width="1.2"/>')
        # Invariant Clifford Torus ring at u = 0, rad = 1
        t_pts = []
        for k in range(65):
            a = 2 * math.pi * k / 64.0
            px = cx + math.cos(a) * scale
            py = cy - (math.sin(a) * 0.32) * scale
            t_pts.append(f"{px:.1f},{py:.1f}")
        lines.append(f'<polyline points="{" ".join(t_pts)}" fill="none" stroke="#fbbf24" stroke-width="3.0"/>')
        hinge_val = (1.0 + mu) / 2.0
        lines.append(f'<text x="{cx}" y="352" fill="#fbbf24" font-family="Consolas, monospace" font-size="11.5" text-anchor="middle">'
                     f'Clifford Hinge N_μ(T²) = {hinge_val:.2f}</text>')
    lines.append('</svg>')
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def build_fig2(out_path: str):
    w, h = 960, 390
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        '<rect width="100%" height="100%" fill="#0b1020"/>',
        '<text x="480" y="28" fill="#f8fafc" font-family="Segoe UI, sans-serif" font-size="16.5" font-weight="bold" text-anchor="middle">'
        'Left: Branchless Rotor vs. ±180° Euler Wrap Reset · Right: Coquaternionic Stratification of 2I (120-Cell)</text>',
        '<rect x="24" y="48" width="445" height="320" rx="10" fill="#131b33" stroke="#24325c"/>',
        '<rect x="491" y="48" width="445" height="320" rx="10" fill="#131b33" stroke="#24325c"/>',
        '<text x="246" y="74" fill="#34d399" font-family="Segoe UI, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">'
        'Crossing ±180°: Naïve atan2 Lerp (Red) vs. Dipolar Rotor (Green)</text>',
    ]
    # Plot angle trajectory from 165 deg to 195 deg (-165 deg wrapped)
    x0, y0, pw, ph = 68, 315, 365, 205
    lines.append(f'<line x1="{x0}" y1="{y0}" x2="{x0+pw}" y2="{y0}" stroke="#475569"/>')
    lines.append(f'<line x1="{x0}" y1="{y0-ph}" x2="{x0}" y2="{y0}" stroke="#475569"/>')
    lines.append(f'<line x1="{x0}" y1="{y0-ph/2:.1f}" x2="{x0+pw}" y2="{y0-ph/2:.1f}" stroke="#334155" stroke-dasharray="4,4"/>')
    lines.append(f'<text x="{x0-8}" y="{y0-ph+6}" fill="#93a4cc" font-size="10" text-anchor="end">+180°</text>')
    lines.append(f'<text x="{x0-8}" y="{y0-ph/2+4:.1f}" fill="#93a4cc" font-size="10" text-anchor="end">0°</text>')
    lines.append(f'<text x="{x0-8}" y="{y0}" fill="#93a4cc" font-size="10" text-anchor="end">−180°</text>')

    naive_pts, rotor_pts = [], []
    a_start = math.radians(165.0)
    a_end = math.radians(195.0)
    a_end_wrap = math.radians(-165.0)
    for k in range(51):
        s = k / 50.0
        px = x0 + s * pw
        ang_naive = (1 - s) * 165.0 + s * (-165.0)
        py_n = y0 - ((ang_naive + 180.0) / 360.0) * ph
        naive_pts.append(f"{px:.1f},{py_n:.1f}")
        # Continuous rotor angle mapped smoothly around +180
        qw = (1 - s) * math.cos(a_start / 2) + s * math.cos(a_end / 2)
        qx = (1 - s) * math.sin(a_start / 2) + s * math.sin(a_end / 2)
        ang_rot = math.degrees(2 * math.atan2(qx, qw))
        if ang_rot < 0:
            ang_rot += 360.0
        # Plot continuous 165..195 band near top
        py_r = y0 - ph + ((195.0 - ang_rot) / 60.0) * 34.0
        rotor_pts.append(f"{px:.1f},{py_r:.1f}")
    lines.append(f'<polyline points="{" ".join(naive_pts)}" fill="none" stroke="#fb7185" stroke-width="2.6"/>')
    lines.append(f'<polyline points="{" ".join(rotor_pts)}" fill="none" stroke="#34d399" stroke-width="3.0"/>')
    lines.append('<text x="246" y="346" fill="#cbd5e1" font-family="Consolas, monospace" font-size="11" text-anchor="middle">'
                 'Ad_μ(−q,v) = Ad_μ(q,v) · 0 branches · 0 sqrt · 0 NaN</text>')

    # Right panel: Coquaternionic Pentagonal Stratification of 2I (120 Icosians)
    lines.append('<text x="713" y="74" fill="#fbbf24" font-family="Segoe UI, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">'
                 'Coquaternionic Norm N_{−1}(q) on Binary Icosahedral 2I (|2I| = 120)</text>')
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    levels = [
        (+1.0, "+1.000", "4 Axial Units (±1,0,0,0), (0,±1,0,0)", "#38bdf8"),
        (+phi / 2, "+φ/2 = +0.809", "24 Golden Icosians (cos 36° shell)", "#34d399"),
        (+1 / (2 * phi), "+φ⁻¹/2 = +0.309", "24 Golden Icosians (cos 72° shell)", "#a78bfa"),
        (0.0, "0.000 (T² Light-Cone)", "16 Hurwitz Units (±½, ±½, ±½, ±½) ∈ T²", "#fbbf24"),
        (-1 / (2 * phi), "−φ⁻¹/2 = −0.309", "24 Golden Icosians (−cos 72° shell)", "#a78bfa"),
        (-phi / 2, "−φ/2 = −0.809", "24 Golden Icosians (−cos 36° shell)", "#34d399"),
        (-1.0, "−1.000", "4 Axial Units (0,0,±1,0), (0,0,0,±1)", "#38bdf8"),
    ]
    for val, lbl, desc, col in levels:
        yy = 208 - val * 102
        lines.append(f'<line x1="525" y1="{yy:.1f}" x2="675" y2="{yy:.1f}" stroke="{col}" stroke-width="3.2"/>')
        lines.append(f'<circle cx="600" cy="{yy:.1f}" r="4.5" fill="{col}"/>')
        lines.append(f'<text x="688" y="{yy+4:.1f}" fill="{col}" font-family="Consolas, monospace" font-size="11" font-weight="bold">{lbl}</text>')
        lines.append(f'<text x="688" y="{yy+17:.1f}" fill="#93a4cc" font-family="Segoe UI, sans-serif" font-size="10">{desc}</text>')
    lines.append('<text x="713" y="350" fill="#cbd5e1" font-family="Consolas, monospace" font-size="11" text-anchor="middle">'
                 '4 + 24 + 24 + 16 + 24 + 24 + 4 = 120 Icosians (S³ / 2I)</text>')
    lines.append('</svg>')
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


if __name__ == "__main__":
    base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    build_fig1(os.path.join(base, "figures", "fig1_phase_modulated_clifford_hinge.svg"))
    build_fig2(os.path.join(base, "figures", "fig2_branchless_rotor_and_icosian_shells.svg"))
    print("Generated both SVG figures cleanly.")
