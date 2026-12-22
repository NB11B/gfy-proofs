#!/usr/bin/env python3
"""Generate the DTBR Pascal's-Triangle Shadow Grammar Atlas (`build_dtbr_pascal_atlas.py`).

Plots the exact 36-operator shadow grammar over Σ = {D, T, B, R}:
  - Apex (Row 0): 4 origin nodes (D=0, T=1, B=legacy prefix, R=escape prefix)
  - Left Wing (B branch): 4 legacy binary operators (BD, BT, BB, BR -> +, -, ×, /)
  - Main Triangle (R branch, k=0..5): exact Pascal binomial buckets w = count('T'),
    exhibiting 1 - 5 - 10 - 10 - 5 - 1 at Row 5 (all 32 escaped operators R{D,T}^5).

Zero `<defs><style>` classes (all inline `DejaVu Sans` attributes) so SVG,
true vector PDF, and high-res PNG render cleanly everywhere.
"""

from __future__ import annotations

import hashlib
import html
import pathlib
import shutil
import subprocess
from collections import defaultdict

BASE_DIR = pathlib.Path(__file__).resolve().parent

LEGACY = [
    ("BD", "x + y", "signed addition (common den retained)"),
    ("BT", "x - y", "NEG(y) then A"),
    ("BB", "x × y", "dependent product M(x, y)"),
    ("BR", "x / y", "divisor swap + M (y ≠ 0 guard)"),
]

ESCAPED_32 = [
    # RDD — Ports & Constants
    ("RDDDDD", "π", "4(arctan(1/2)+arctan(1/3))", "RDD"),
    ("RDDDDT", "e", "EX(1)", "RDD"),
    ("RDDDTD", "i", "(0, 1) imaginary chart", "RDD"),
    ("RDDDTT", "-1", "NEG(1)", "RDD"),
    ("RDDTDD", "1", "unit seed", "RDD"),
    ("RDDTDT", "2", "D(1) binary fan", "RDD"),
    ("RDDTTD", "x", "port x lookup", "RDD"),
    ("RDDTTT", "y", "port y lookup", "RDD"),
    # RDT — Unary Core
    ("RDTDDD", "exp(x)", "EX(x)", "RDT"),
    ("RDTDDT", "ln(x)", "LG(x)", "RDT"),
    ("RDTDTD", "inv(x)", "swap / Q(1, x)", "RDT"),
    ("RDTDTT", "half(x)", "H(x) den ×2", "RDT"),
    ("RDTTDD", "minus(x)", "NEG(x) swap", "RDT"),
    ("RDTTDT", "√x", "0 or EX(H(LG(x)))", "RDT"),
    ("RDTTTD", "sqr(x)", "M(x, x)", "RDT"),
    ("RDTTTT", "σ(x)", "(1+exp(-x))⁻¹", "RDT"),
    # RTD — Trig & Hyperbolic I
    ("RTDDDD", "sin(x)", "Q(S(p, m), 2i)", "RTD"),
    ("RTDDDT", "cos(x)", "H(A(p, m))", "RTD"),
    ("RTDDTD", "tan(x)", "Q(sin x, cos x)", "RTD"),
    ("RTDDTT", "arcsin(x)", "IM LG(√(1-x²)+ix)", "RTD"),
    ("RTDTDD", "arccos(x)", "IM LG(x+i√(1-x²))", "RTD"),
    ("RTDTDT", "arctan(x)", "IM LG(1+ix)", "RTD"),
    ("RTDTTD", "sinh(x)", "H(S(u, v))", "RTD"),
    ("RTDTTT", "cosh(x)", "H(A(u, v))", "RTD"),
    # RTT — Hyperbolic II & Binary
    ("RTTDDD", "tanh(x)", "Q(sinh x, cosh x)", "RTT"),
    ("RTTDDT", "arsinh(x)", "LG(x+√(x²+1))", "RTT"),
    ("RTTDTD", "arcosh(x)", "LG(x+√(x-1)√(x+1))", "RTT"),
    ("RTTDTT", "artanh(x)", "H(LG(Q(1+x,1-x)))", "RTT"),
    ("RTTTDD", "logₓ(y)", "Q(LG(y), LG(x))", "RTT"),
    ("RTTTDT", "pow(x,y)", "EX(M(y, LG(x)))", "RTT"),
    ("RTTTTD", "avg(x,y)", "H(A(x, y))", "RTT"),
    ("RTTTTT", "hypot(x,y)", "√(A(M(x,x),M(y,y)))", "RTT"),
]

FAM_COLOR = {
    "RDD": "#15803d",  # emerald: ports & constants
    "RDT": "#1d4ed8",  # blue: unary core
    "RTD": "#be123c",  # crimson: trig & hyp I
    "RTT": "#7c3aed",  # violet: hyp II & binary
}


def main() -> int:
    assert len(LEGACY) == 4 and len(ESCAPED_32) == 32
    W, H = 2640, 1816
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 -36 {W} {H}">',
        f'<rect x="0" y="-36" width="{W}" height="{H}" fill="#f8fafc"/>',
        '<text x="48" y="52" font-family="DejaVu Sans, sans-serif" font-size="30" font-weight="bold" fill="#0f172a">DTBR Pascal’s-Triangle Shadow Grammar Atlas (36 Registered Operators)</text>',
        '<text x="48" y="80" font-family="DejaVu Sans, sans-serif" font-size="13.5" fill="#475569">Σ = {D, T, B, R} (D=0, T=1) · Left wing: 4 legacy binary tags (B{D,T,B,R}) · Main triangle: 32 escaped operators (R{D,T}⁵) bucketed by Hamming weight k = count(T) → 1-5-10-10-5-1</text>',
        # Legend strip
        '<g transform="translate(48, 96)">',
        '<rect x="0" y="0" width="14" height="14" rx="3" fill="#b45309"/><text x="20" y="12" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#334155">Legacy B-prefix (4)</text>',
        '<rect x="175" y="0" width="14" height="14" rx="3" fill="#15803d"/><text x="195" y="12" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#334155">RDD: Ports &amp; Constants (8)</text>',
        '<rect x="395" y="0" width="14" height="14" rx="3" fill="#1d4ed8"/><text x="415" y="12" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#334155">RDT: Unary Core (8)</text>',
        '<rect x="575" y="0" width="14" height="14" rx="3" fill="#be123c"/><text x="595" y="12" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#334155">RTD: Trig &amp; Hyp I (8)</text>',
        '<rect x="765" y="0" width="14" height="14" rx="3" fill="#7c3aed"/><text x="785" y="12" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#334155">RTT: Hyp II &amp; Binary (8)</text>',
        '</g>',
    ]

    # Row 0: 4 origins
    origins = [
        ("D", "bit 0 / binary fan", "#334155", 820),
        ("T", "bit 1 / ternary fan", "#334155", 1040),
        ("B", "legacy prefix (4)", "#b45309", 1260),
        ("R", "escape prefix (32)", "#0f172a", 1480),
    ]
    origin_pos = {}
    for sym, sub, col, x in origins:
        y = 136
        parts.append(f'<rect x="{x}" y="{y}" width="180" height="58" rx="10" fill="{col}"/>')
        parts.append(f'<text x="{x+14}" y="{y+26}" font-family="DejaVu Sans, sans-serif" font-size="18" font-weight="bold" fill="#ffffff">{sym}</text>')
        parts.append(f'<text x="{x+40}" y="{y+25}" font-family="DejaVu Sans, sans-serif" font-size="11.5" fill="#e2e8f0">{html.escape(sub)}</text>')
        parts.append(f'<text x="{x+14}" y="{y+46}" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#cbd5e1">Row 0 origin</text>')
        origin_pos[sym] = (x + 90, y + 58)

    # Left Wing: Legacy B-prefix 4 binary operators
    parts.append('<rect x="44" y="232" width="370" height="398" rx="12" fill="#fefce8" stroke="#ca8a04" stroke-width="1.6"/>')
    parts.append('<text x="60" y="258" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#92400e">LEFT WING — LEGACY BINARY TAGS (B-PREFIX)</text>')
    bx, by = origin_pos["B"]
    for idx, (tag, op, recipe) in enumerate(LEGACY):
        ny = 278 + idx * 84
        parts.append(f'<path d="M {bx} {by} C {bx} {by+30}, 414 {ny+32}, 394 {ny+32}" fill="none" stroke="#b45309" stroke-width="1.5" stroke-opacity="0.45"/>')
        parts.append(f'<rect x="60" y="{ny}" width="336" height="66" rx="8" fill="#b45309"/>')
        parts.append(f'<text x="74" y="{ny+24}" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">{tag}   →   {html.escape(op)}</text>')
        parts.append(f'<text x="74" y="{ny+47}" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#fef3c7">{html.escape(recipe)}</text>')

    # Main Triangle Header
    parts.append('<rect x="444" y="232" width="2152" height="1508" rx="12" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.6"/>')
    parts.append('<text x="466" y="258" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#0f172a">MAIN PASCAL’S TRIANGLE — ESCAPED {D, T} EXPANSION UNDER R (ROWS k = 0..5, COUNT BY HAMMING WEIGHT w = count(T))</text>')

    # Compute Pascal binomial cells for k=0..5
    # Row y positions
    row_y = {0: 280, 1: 355, 2: 432, 3: 515, 4: 598, 5: 695}
    tri_left, tri_right = 470, 2566
    tri_mid = (tri_left + tri_right) / 2
    col_step = 350

    def cell_xy(k: int, w: int) -> tuple[float, float]:
        x = tri_mid + (w - k / 2) * col_step
        return (x, row_y[k])

    # Draw R -> R(0) edge
    rx0, ry0 = origin_pos["R"]
    c0x, c0y = cell_xy(0, 0)
    parts.append(f'<path d="M {rx0} {ry0} C {rx0} {ry0+40}, {c0x} {c0y-30}, {c0x} {c0y}" fill="none" stroke="#0f172a" stroke-width="2" stroke-opacity="0.6"/>')

    # Draw Pascal transition edges for k=0..4 -> k+1 (D: w->w, T: w->w+1)
    for k in range(5):
        for w in range(k + 1):
            x1, y1 = cell_xy(k, w)
            xd, yd = cell_xy(k + 1, w)
            xt, yt = cell_xy(k + 1, w + 1)
            parts.append(f'<path d="M {x1} {y1+42} C {x1} {y1+62}, {xd} {yd-22}, {xd} {yd}" fill="none" stroke="#475569" stroke-width="1.3" stroke-opacity="0.45"/>')
            parts.append(f'<path d="M {x1} {y1+42} C {x1} {y1+62}, {xt} {yt-22}, {xt} {yt}" fill="none" stroke="#2563eb" stroke-width="1.3" stroke-opacity="0.45" stroke-dasharray="4,3"/>')

    # Draw Pascal nodes for k=0..4
    from math import comb
    for k in range(5):
        for w in range(k + 1):
            cx, cy = cell_xy(k, w)
            cnt = comb(k, w)
            bw = 170 if k <= 2 else 160
            fill = "#0f172a" if k == 0 else ("#1e293b" if k < 4 else "#334155")
            parts.append(f'<rect x="{cx - bw/2:.1f}" y="{cy}" width="{bw}" height="42" rx="8" fill="{fill}"/>')
            parts.append(f'<text x="{cx:.1f}" y="{cy+18}" text-anchor="middle" font-family="DejaVu Sans, sans-serif" font-size="11.5" font-weight="bold" fill="#ffffff">R·{{D^{k-w},T^{w}}}  (C({k},{w})={cnt})</text>')
            parts.append(f'<text x="{cx:.1f}" y="{cy+33}" text-anchor="middle" font-family="DejaVu Sans, sans-serif" font-size="9.5" fill="#cbd5e1">row {k}, weight {w}</text>')

    # Group all 32 Row-5 escaped operators by Hamming weight w = count('T') in the 5-bit suffix
    buckets: dict[int, list[tuple[str, str, str, str]]] = defaultdict(list)
    for row in ESCAPED_32:
        tag = row[0]
        w = tag[1:].count("T")
        buckets[w].append(row)

    # Verify exact Pascal counts 1-5-10-10-5-1!
    assert [len(buckets[w]) for w in range(6)] == [1, 5, 10, 10, 5, 1], "Pascal counts mismatch!"

    # Draw Row 5 bucket headers + stacked leaf operator cards
    card_w, card_h, card_gap = 312, 84, 12
    for w in range(6):
        cx, cy = cell_xy(5, w)
        cnt = len(buckets[w])
        parts.append(f'<rect x="{cx - card_w/2:.1f}" y="{cy}" width="{card_w}" height="38" rx="8" fill="#0f172a"/>')
        parts.append(f'<text x="{cx:.1f}" y="{cy+24}" text-anchor="middle" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#ffffff">w={w}  ({5-w}D, {w}T)  ·  C(5,{w}) = {cnt}</text>')
        for i, (tag, op, recipe, fam) in enumerate(sorted(buckets[w])):
            ny = cy + 50 + i * (card_h + card_gap)
            col = FAM_COLOR[fam]
            parts.append(f'<rect x="{cx - card_w/2:.1f}" y="{ny}" width="{card_w}" height="{card_h}" rx="8" fill="{col}"/>')
            parts.append(f'<text x="{cx - card_w/2 + 12:.1f}" y="{ny+24}" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#ffffff">{tag}   ({fam})</text>')
            parts.append(f'<text x="{cx - card_w/2 + 12:.1f}" y="{ny+48}" font-family="DejaVu Sans, sans-serif" font-size="13.5" font-weight="bold" fill="#fef9c3">{html.escape(op)}</text>')
            parts.append(f'<text x="{cx - card_w/2 + 12:.1f}" y="{ny+69}" font-family="DejaVu Sans, sans-serif" font-size="10.5" fill="#f1f5f9">{html.escape(recipe)}</text>')

    parts.append('</svg>')
    svg_str = "\n".join(parts)

    svg_out = BASE_DIR / "dtbr_pascal_atlas.svg"
    pdf_out = BASE_DIR / "dtbr_pascal_atlas.pdf"
    png_out = BASE_DIR / "dtbr_pascal_atlas.png"
    svg_out.write_text(svg_str, encoding="utf-8")
    print(f"PASCAL_SVG_OK: {svg_out} bytes={svg_out.stat().st_size} sha256={hashlib.sha256(svg_out.read_bytes()).hexdigest()}")

    if shutil.which("rsvg-convert"):
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(pdf_out), str(svg_out)], check=True)
        subprocess.run(["rsvg-convert", "-z", "2.0", "-o", str(png_out), str(svg_out)], check=True)
    elif shutil.which("inkscape"):
        subprocess.run(["inkscape", str(svg_out), "--export-type=pdf", f"--export-filename={pdf_out}"], check=True)
        subprocess.run(["inkscape", str(svg_out), "--export-type=png", "--export-dpi=180", f"--export-filename={png_out}"], check=True)
    else:
        import cairosvg  # type: ignore
        cairosvg.svg2pdf(bytestring=svg_str.encode("utf-8"), write_to=str(pdf_out))
        cairosvg.svg2png(bytestring=svg_str.encode("utf-8"), write_to=str(png_out), scale=2.0)

    print(f"PASCAL_PDF_OK: {pdf_out} bytes={pdf_out.stat().st_size} sha256={hashlib.sha256(pdf_out.read_bytes()).hexdigest()}")
    print(f"PASCAL_PNG_OK: {png_out} bytes={png_out.stat().st_size} sha256={hashlib.sha256(png_out.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
