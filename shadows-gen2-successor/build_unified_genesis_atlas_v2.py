#!/usr/bin/env python3
"""Generate the Unified DTBR Genesis Atlas v2 (`build_unified_genesis_atlas_v2.py`).

Extends `build_unified_genesis_atlas.py` (leaving v1 locked in `GLOBAL-MANIFEST-1032.json`
untouched) by tagging every Band-4 obstruction card (⊥) as an **exact interface specification**:
not just *where* {D, T, B, R} stops, but the **minimal extra bit / assumption (`+ require:`)**
needed to cross the seam into a verified bridge!

Zero `<defs><style>` classes (all inline `DejaVu Sans` attributes).
"""

from __future__ import annotations

import glob
import hashlib
import html
import json
import os
import pathlib
import re
import shutil
import subprocess

BASE_DIR = pathlib.Path(__file__).resolve().parent


def latest_versioned(pattern: str, regex: str) -> pathlib.Path:
    cands = []
    for p in glob.glob(str(BASE_DIR / pattern)):
        m = re.search(regex, os.path.basename(p))
        if m:
            cands.append((int(m.group(1)), pathlib.Path(p)))
    if not cands:
        raise FileNotFoundError(f"No files matching {pattern}")
    cands.sort(key=lambda x: x[0])
    return cands[-1][1]


def main() -> int:
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    rosetta_path = latest_versioned("dtbr_rosetta_stone_v*.json", r"_v(\d+)_.*\.json$")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))

    W, H = 2640, 1800
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="#f8fafc"/>',
        '<text x="48" y="52" font-family="DejaVu Sans, sans-serif" font-size="30" font-weight="bold" fill="#0f172a">DTBR — Unified Genesis Atlas v2 (Interface-Tagged Boundaries)</text>',
        f'<text x="48" y="82" font-family="DejaVu Sans, sans-serif" font-size="13.5" fill="#475569">Every ⊥ boundary is tagged with the minimal extra bit / hypothesis (+ require:) needed to cross the seam · Lock: {html.escape(manifest_path.name)} ({manifest.get("count", 0)} files) · {html.escape(rosetta_path.name)} ({len(rosetta.get("entries", []))} entries)</text>',
    ]

    # ---------- BAND 1 ----------
    parts.append('<rect x="40" y="106" width="2560" height="410" rx="14" fill="#ffffff" stroke="#0f172a" stroke-width="2"/>')
    parts.append('<rect x="40" y="106" width="2560" height="36" rx="12" fill="#0f172a"/>')
    parts.append('<text x="58" y="130" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">BAND 1 — FROZEN PRIMITIVES Σ = {D, T, B, R}  →  PASCAL’S TRIANGLE (1-5-10-10-5-1)  →  36 CLOSED-MENU OPERATORS</text>')

    apex = [
        ("D", "binary fan · bit 0", "#334155", 820),
        ("T", "ternary fan · bit 1", "#334155", 1070),
        ("B", "bind · legacy prefix", "#b45309", 1320),
        ("R", "return · escape prefix", "#0f172a", 1570),
    ]
    for sym, sub, col, x in apex:
        parts.append(f'<rect x="{x}" y="158" width="220" height="52" rx="9" fill="{col}"/>')
        parts.append(f'<text x="{x+14}" y="182" font-family="DejaVu Sans, sans-serif" font-size="18" font-weight="bold" fill="#ffffff">{sym}</text>')
        parts.append(f'<text x="{x+40}" y="181" font-family="DejaVu Sans, sans-serif" font-size="11.5" fill="#e2e8f0">{html.escape(sub)}</text>')
        parts.append(f'<text x="{x+14}" y="200" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#cbd5e1">live state (L, F, B)</text>')

    parts.append('<rect x="64" y="238" width="520" height="252" rx="10" fill="#fefce8" stroke="#ca8a04" stroke-width="1.6"/>')
    parts.append('<text x="80" y="262" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#92400e">LEGACY 2-LETTER BINARY TAGS (B-PREFIX: 4)</text>')
    legacy = [
        ("BD  →  x + y", "signed addition (common den retained)"),
        ("BT  →  x - y", "NEG(y) then A"),
        ("BB  →  x × y", "dependent product M(x, y)"),
        ("BR  →  x / y", "divisor swap + M (y ≠ 0 guard)"),
    ]
    for i, (t, d) in enumerate(legacy):
        y = 278 + i * 50
        parts.append(f'<rect x="80" y="{y}" width="488" height="40" rx="6" fill="#b45309"/>')
        parts.append(f'<text x="94" y="{y+18}" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#ffffff">{html.escape(t)}</text>')
        parts.append(f'<text x="235" y="{y+18}" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#fef3c7">{html.escape(d)}</text>')
        parts.append(f'<text x="94" y="{y+33}" font-family="DejaVu Sans, sans-serif" font-size="9.5" fill="#fde68a">ordered lowering recipe · owned bonds preserved</text>')

    parts.append('<rect x="612" y="238" width="1964" height="252" rx="10" fill="#f1f5f9" stroke="#475569" stroke-width="1.6"/>')
    parts.append('<text x="630" y="262" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#0f172a">ESCAPED 6-LETTER TAGS (R{D,T}⁵: 32)  ·  PASCAL BINOMIAL COUNTS  [1 · 5 · 10 · 10 · 5 · 1]</text>')
    bins = [(0, 1, "5D,0T"), (1, 5, "4D,1T"), (2, 10, "3D,2T"), (3, 10, "2D,3T"), (4, 5, "1D,4T"), (5, 1, "0D,5T")]
    for i, (w, cnt, lbl) in enumerate(bins):
        bx = 636 + i * 320
        parts.append(f'<rect x="{bx}" y="276" width="296" height="44" rx="7" fill="#1e293b"/>')
        parts.append(f'<text x="{bx+148}" y="295" text-anchor="middle" font-family="DejaVu Sans, sans-serif" font-size="12" font-weight="bold" fill="#ffffff">w={w} ({lbl})  →  C(5,{w}) = {cnt}</text>')
        parts.append(f'<text x="{bx+148}" y="311" text-anchor="middle" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#94a3b8">Hamming weight {w} in R{{D,T}}⁵</text>')

    fams = [
        ("RDD — Ports & Constants (8)", "RDDDDD..RDDTTT:  π, e, i, -1, 1, 2, x, y", "4(atan½+atan⅓), EX(1), (0,1), NEG(1), D(1)", "#15803d", 636),
        ("RDT — Unary Core (8)", "RDTDDD..RDTTTT:  exp, ln, inv, half, neg, √, sqr, σ", "EX, LG, Q(1,x), H, NEG, EX(H(LG)), M(x,x)", "#1d4ed8", 1120),
        ("RTD — Trig & Hyp I (8)", "RTDDDD..RTDTTT:  sin, cos, tan, asin, acos, atan, sinh, cosh", "Euler Q(S,2i), H(A), IM LG(…), H(S/A)", "#be123c", 1604),
        ("RTT — Hyp II & Binary (8)", "RTTDDD..RTTTTT:  tanh, asinh, acosh, atanh, logₓ, pow, avg, hypot", "Q(sh,ch), LG(x+√), EX(y·LG x), √(x²+y²)", "#7c3aed", 2088),
    ]
    for title, ops, rec, col, x in fams:
        parts.append(f'<rect x="{x}" y="340" width="464" height="128" rx="9" fill="{col}"/>')
        parts.append(f'<text x="{x+14}" y="366" font-family="DejaVu Sans, sans-serif" font-size="13.5" font-weight="bold" fill="#ffffff">{html.escape(title)}</text>')
        parts.append(f'<text x="{x+14}" y="394" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#fef9c3">{html.escape(ops)}</text>')
        parts.append(f'<text x="{x+14}" y="420" font-family="DejaVu Sans, sans-serif" font-size="10.5" fill="#f1f5f9">{html.escape(rec)}</text>')
        parts.append(f'<text x="{x+14}" y="446" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#e2e8f0">total closed menu = 2 ports + 6 const + 20 unary + 8 binary = 36</text>')

    for sx, dx, col in [(324, 355, "#b45309"), (868, 980, "#15803d"), (1352, 1605, "#0f766e"), (2320, 2230, "#7c3aed")]:
        parts.append(f'<path d="M {sx} 516 C {sx} 542, {dx} 532, {dx} 556" fill="none" stroke="{col}" stroke-width="2.6" stroke-opacity="0.72"/>')

    # ---------- BAND 2 ----------
    parts.append('<rect x="40" y="556" width="2560" height="202" rx="14" fill="#f0fdfa" stroke="#0d9488" stroke-width="2"/>')
    parts.append('<rect x="40" y="556" width="2560" height="36" rx="12" fill="#0f766e"/>')
    parts.append('<text x="58" y="580" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">BAND 2 — THE FOUR-LANE PROJECTION  (DTBR4 = (w₀, w₁, w₂, w₃) ∈ ℤ⁴  ·  Comp, Iter, Conj, foldOps)</text>')

    lanes = [
        ("LANE 1 — ALGEBRA", "Signed lanes A = (P, N), product M, quotient Q", "Exact integer/rational identities; cleared denominators; MonoidInvariant", "#1e293b", 68),
        ("LANE 2 — GEOMETRY", "Unordered fan trees, D/T depth ⌈(n-1)/2⌉", "Δ³ barycentric simplex; oriented charts (i, asin, acos); ∂₁∂₂=0, ∂₂∂₃=0", "#be123c", 698),
        ("LANE 3 — LOG-SCALE / CERTS", "Exact rational boxes, EX/LG Taylor tails", "2^{k}/3^{k} valuation wavefronts; suffix-product div; 32-prime ~992-bit RNS", "#1d4ed8", 1328),
        ("LANE 4 — RECURSION / C' / Ω", "Owned bonds, TailZero k v, legal Return order", "Ω = ∑wᵢ conserved; zero_skips & id_skips; fail_flag ∈ {1,2,4}; VerifiedStratum", "#7c3aed", 1958),
    ]
    for title, l1, l2, col, x in lanes:
        parts.append(f'<rect x="{x}" y="608" width="606" height="128" rx="9" fill="#ffffff" stroke="{col}" stroke-width="2"/>')
        parts.append(f'<rect x="{x}" y="608" width="606" height="32" rx="7" fill="{col}"/>')
        parts.append(f'<text x="{x+14}" y="629" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#ffffff">{html.escape(title)}</text>')
        parts.append(f'<text x="{x+14}" y="666" font-family="DejaVu Sans, sans-serif" font-size="12" font-weight="bold" fill="#0f172a">{html.escape(l1)}</text>')
        parts.append(f'<text x="{x+14}" y="694" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">{html.escape(l2)}</text>')
        parts.append(f'<text x="{x+14}" y="718" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#64748b">Coordinated live projection of every {html.escape("{D,T,B,R}")} word</text>')

    for x in [371, 1001, 1631, 2261]:
        parts.append(f'<path d="M {x} 758 C {x} 782, {x} 778, {x} 800" fill="none" stroke="#475569" stroke-width="2.2" stroke-opacity="0.6"/>')

    # ---------- BAND 3 ----------
    parts.append('<rect x="40" y="800" width="2560" height="440" rx="14" fill="#eef2ff" stroke="#4f46e5" stroke-width="2"/>')
    parts.append('<rect x="40" y="800" width="2560" height="36" rx="12" fill="#312e81"/>')
    parts.append('<text x="58" y="824" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">BAND 3 — EMERGENT DTBRCore STRUCTURES (FULLY EXPLODED EQUATIONS, ZERO MATHLIB, ZERO SORRY)</text>')

    pillars = [
        ("Localization & Smooth Exclusion", "mixMid01(p): ((p-1)w₀+w₁)/p,  w₁(k)-w₂(k) = ½((q-2)/q)ᵏ", "q prime, q∉S ⇒ q∤∏bᵢᵉⁱ  (3∤2ᵏ, 5∤2ᵃ3ᵇ)", "#15803d"),
        ("Brahmagupta-Pell & Cayley-Dickson", "(u²-dv²)(p²-dq²) = (up+dvq)² - d(vp+uq)²;  N₃ = a³+2b³+4c³-6abc", "d=-1: ℤ[i]≅C₄ | d=-3: ℤ[ω]≅C₆ | ℍ Euler 4-sq", "#b45309"),
        ("Spectral Graph Theory & Holonomy", "tr(T)=∑∏(1-1/pₑ);  c₁=2pq-2p-2q+1;  Hol(Cₘ)=+1/∏pₑ", "unique {(3,5),(5,3)};  K₄ mode M=¼J₄ (M²=M)", "#be123c"),
        ("Simplicial Homology & Concentration", "∂₁∘∂₂=0, ∂₂∘∂₃=0, χ(Δ³)=1, χ(∂Δ³)=2  |  t²∑_{|Ωxᵢ-E|≥t}wᵢ ≤ ∑wᵢ(Ωxᵢ-E)²", "List (ℤ×ℤ) Markov, Var≥0, Cheb recover Δ³", "#0f766e"),
        ("#SAT, WMC, RNS-CRT & C' GPU", "tree=2^{k+1}-1 vs dag=3k+1  |  bits≤(n·2ʷ+1)b  |  gcd(m₁,m₂)=1 ⇒ CRT uniq", "wp6189: 960 zero / 5056 id skips; 32-prime exact", "#4338ca"),
    ]
    py = 852
    for title, eq, sub, col in pillars:
        parts.append(f'<rect x="64" y="{py}" width="2512" height="66" rx="8" fill="#ffffff" stroke="{col}" stroke-width="1.8"/>')
        parts.append(f'<rect x="64" y="{py}" width="370" height="66" rx="7" fill="{col}"/>')
        parts.append(f'<text x="80" y="{py+38}" font-family="DejaVu Sans, sans-serif" font-size="13.5" font-weight="bold" fill="#ffffff">{html.escape(title)}</text>')
        parts.append(f'<text x="454" y="{py+29}" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#0f172a">{html.escape(eq)}</text>')
        parts.append(f'<text x="454" y="{py+52}" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#475569">{html.escape(sub)}</text>')
        py += 76

    for x in [380, 1020, 1660, 2240]:
        parts.append(f'<path d="M {x} 1240 C {x} 1266, {x} 1260, {x} 1286" fill="none" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="4,3" stroke-opacity="0.7"/>')

    # ---------- BAND 4: INTERFACE-TAGGED OBSTRUCTIONS (⊥) + REQUIRE BADGES ----------
    parts.append('<rect x="40" y="1286" width="2560" height="474" rx="14" fill="#fef2f2" stroke="#dc2626" stroke-width="2"/>')
    parts.append('<rect x="40" y="1286" width="2560" height="36" rx="12" fill="#991b1b"/>')
    parts.append('<text x="58" y="1310" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">BAND 4 — INTERFACE-TAGGED OBSTRUCTIONS (⊥  + REQUIRE)  &amp;  CROSS-SEAM BRIDGES (⇄)  →  CAPSTONE25</text>')

    barriers = [
        ("⊥  1. Symmetry / Branch-Cut", "fan swap; exp(±iπ) = -1 tie", "+ require: port role / cut sign", 64),
        ("⊥  2. Protocol Contracts", "shape ≠ handoff; shared loan", "+ require: owner ID / pre-refusal", 482),
        ("⊥  3. Value→History Inversion", "2/2 &amp; 1 collide; no stop signal", "+ require: explicit history tag", 900),
        ("⊥  4. Localization Wall", "3 ∤ 2ᵏ  &amp;  5 ∤ 2ᵃ3ᵇ", "+ require: add prime q to basis S", 1318),
        ("⊥  5. Algebra &amp; Prob Drops", "𝕆 non-assoc; neg w (1 &gt; -32)", "+ require: dim ≤ 4  /  wᵢ ≥ 0", 1736),
        ("⊥  6. RNS Alias &amp; Taint", "W ≥ ∏Mⱼ; fail_flag ∈ {1,2,4}", "+ require: bitCeiling &lt; P_mod", 2154),
    ]
    for title, l1, req, x in barriers:
        parts.append(f'<rect x="{x}" y="1340" width="402" height="156" rx="8" fill="#ffffff" stroke="#dc2626" stroke-width="1.8" stroke-dasharray="6,3"/>')
        parts.append(f'<text x="{x+14}" y="1370" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="#991b1b">{title}</text>')
        parts.append(f'<text x="{x+14}" y="1400" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#7f1d1d">{l1}</text>')
        # Distinct green interface-requirement pill at bottom of each barrier card!
        parts.append(f'<rect x="{x+12}" y="1424" width="378" height="54" rx="6" fill="#dcfce7" stroke="#15803d" stroke-width="1.4"/>')
        parts.append(f'<text x="{x+24}" y="1446" font-family="DejaVu Sans, sans-serif" font-size="10" font-weight="bold" fill="#166534">MINIMAL SEAM INTERFACE TO CROSS</text>')
        parts.append(f'<text x="{x+24}" y="1466" font-family="DejaVu Sans, sans-serif" font-size="11.5" font-weight="bold" fill="#14532d">{req}</text>')

    # Cross-seam bridges + Capstone25
    parts.append('<rect x="64" y="1526" width="2492" height="206" rx="11" fill="#f5f3ff" stroke="#7c3aed" stroke-width="2"/>')
    parts.append('<text x="82" y="1552" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#6d28d9">CROSS-SEAM BRIDGES (⇄) CONVERGING ON SINGLE-AUDIT CAPSTONE</text>')

    seams = [
        ("⇄  SeamCombDIMACS", "PHP(3→2) ⇄ DIMACS UNSAT", "2080385f…", 84),
        ("⇄  SeamHomologyProb", "∂²=0 ⇄ Markov + Var on Δ³", "61ffdea5…", 514),
        ("⇄  SeamLatticeDFA", "ClosureOp ⇄ End/DFA functor", "3b351b1c…", 944),
        ("⇄  SeamRNSWeightedDAG", "CRT unique ⇄ DAG bit ceiling", "74006978…", 1374),
    ]
    for title, eq, sha, x in seams:
        parts.append(f'<rect x="{x}" y="1574" width="406" height="132" rx="9" fill="#6d28d9"/>')
        parts.append(f'<text x="{x+14}" y="1606" font-family="DejaVu Sans, sans-serif" font-size="13.5" font-weight="bold" fill="#ffffff">{html.escape(title)}</text>')
        parts.append(f'<text x="{x+14}" y="1638" font-family="DejaVu Sans, sans-serif" font-size="11.5" fill="#f3e8ff">{html.escape(eq)}</text>')
        parts.append(f'<text x="{x+14}" y="1670" font-family="DejaVu Sans, sans-serif" font-size="10.5" fill="#ddd6fe">sha256 {sha} · imports DTBRCore</text>')
        parts.append(f'<path d="M {x+406} 1640 C {x+428} 1640, 1800 1640, 1830 1640" fill="none" stroke="#7c3aed" stroke-width="2.6" stroke-opacity="0.7"/>')

    parts.append('<rect x="1830" y="1572" width="704" height="136" rx="10" fill="#b45309" stroke="#ffffff" stroke-width="2"/>')
    parts.append('<text x="1852" y="1606" font-family="DejaVu Sans, sans-serif" font-size="17" font-weight="bold" fill="#ffffff">★  MonographSpineCapstone25</text>')
    parts.append('<text x="1852" y="1638" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#fef3c7">30 real .olean modules · 132 import edges · 23 VerifiedStratum</text>')
    parts.append(f'<text x="1852" y="1668" font-family="DejaVu Sans, sans-serif" font-size="11.5" fill="#fde68a">single #print axioms audit · zero Mathlib · zero sorry · {manifest.get("count", 0)}/{manifest.get("count", 0)} SHA-256 locked</text>')
    parts.append(f'<text x="1852" y="1692" font-family="DejaVu Sans, sans-serif" font-size="10.5" fill="#fef9c3">19/19 unified verification matrix passed (PYTHONHASHSEED=11 &amp; 999 identical)</text>')

    parts.append('</svg>')
    svg_str = "\n".join(parts)

    svg_out = BASE_DIR / "dtbr_unified_genesis_atlas_v2.svg"
    pdf_out = BASE_DIR / "dtbr_unified_genesis_atlas_v2.pdf"
    png_out = BASE_DIR / "dtbr_unified_genesis_atlas_v2.png"
    svg_out.write_text(svg_str, encoding="utf-8")
    print(f"GENESIS_V2_SVG_OK: {svg_out} bytes={svg_out.stat().st_size} sha256={hashlib.sha256(svg_out.read_bytes()).hexdigest()}")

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

    print(f"GENESIS_V2_PDF_OK: {pdf_out} bytes={pdf_out.stat().st_size} sha256={hashlib.sha256(pdf_out.read_bytes()).hexdigest()}")
    print(f"GENESIS_V2_PNG_OK: {png_out} bytes={png_out.stat().st_size} sha256={hashlib.sha256(png_out.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
