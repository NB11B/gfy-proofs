#!/usr/bin/env python3
"""Auto-populating Exploded First-Principles Equation Atlas (`build_exploded_atlas.py`).

Renders EVERY Layer 0 -> Layer 5 equation fully expanded down to `DTBR4` (ℤ⁴),
`Comp`, `Iter`, `Conj`, and `foldOps`, plus explicit negative controls (⊥).
Reads the latest `dtbr_rosetta_stone_v*.json` and `GLOBAL-MANIFEST-*.json` for
live entry counts and lock watermarks. Zero `<defs><style>` classes (all inline
`DejaVu Sans` attributes) for crisp vector PDF & high-res PNG export.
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
    rosetta_path = latest_versioned("dtbr_rosetta_stone_v*.json", r"_v(\d+)_.*\.json$")
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    layers = [
        (
            "LAYER 0 — ROOT CARRIER, COMBINATORS & THREE SHARED LAWS (DTBRCore.lean)",
            "#0f172a", "#f1f5f9", "#64748b",
            [
                ("Carrier & Mass", "w = (w₀, w₁, w₂, w₃) ∈ ℤ⁴  (DTBR4)     |     Ω(w) = w₀ + w₁ + w₂ + w₃", False),
                ("Combinators", "Comp(g,f)(x) = g(f(x))    |    Iter(f,0,x) = x    |    Iter(f,k+1,x) = Iter(f,k,f(x))", False),
                ("Conj & Fold", "Conj(g,g⁻¹,f)(x) = g⁻¹(f(g(x)))    |    foldOps([f₁,…,fₘ], x) = fₘ(…f₁(x)…)", False),
                ("1. MonoidInvariant", "N(1)=1 ∧ N(xy)=N(x)N(y)  ⇒  (N(u)=1  ⇒  N(Iter(Lᵤ, k, x)) = N(x))", False),
                ("2. SmoothExclusion", "q>1 ∧ (q∣ab → q∣a ∨ q∣b) ∧ (∀bᵢ∈S, q∤bᵢ)  ⇒  q ∤ ∏ bᵢᵉⁱ", False),
                ("3. FoldInvariant", "(∀f∈ops, P(x)→P(f(x)))  ⇒  (P(x)→P(foldOps(ops,x)))     [preserves TailZero k v]", False),
                ("VerifiedStratum", "structure VerifiedStratum := (name, α, op, inv, preserves, negWitness, negBreaks : ¬ inv negWitness)", False),
            ],
        ),
        (
            "LAYER 1 — EXACT LOCALIZATION & VALUATION WAVEFRONTS (ℤ[1/p])",
            "#15803d", "#f0fdf4", "#16a34a",
            [
                ("Edge Smoothing", "mixMid01(p):  (w₀, w₁) ↦ (((p-1)w₀ + w₁)/p ,  (w₀ + (p-1)w₁)/p),     p > 1", False),
                ("Diff Contraction", "w₁(k) - w₂(k) = (1/2) · ((q-2)/q)ᵏ     |     w₁(k) + w₂(k) = 1/2", False),
                ("3-Way Parity", "q=2: collapse (den=4)   |   odd q≥3: 2·qᵏ irreducible   |   even q≥4: 2-adic gcd cancel", False),
                ("⊥ Obstruction", "∀ d ∈ ℕ,  3 ∤ 2ᵈ   ⇒   1/3 ∉ ℤ[1/2]      |      ∀ a,b ∈ ℕ,  5 ∤ 2ᵃ·3ᵇ   ⇒   1/5 ∉ ℤ[1/2, 1/3]", True),
            ],
        ),
        (
            "LAYER 2 — NUMBER FIELDS & THE CAYLEY-DICKSON / HURWITZ TOWER",
            "#b45309", "#fefce8", "#ca8a04",
            [
                ("Brahmagupta-Pell", "(u² - d·v²)(p² - d·q²) = (up + dvq)² - d(vp + uq)²     (∀ d ∈ ℤ)", False),
                ("Specializations", "d = -1 ⇒ ℤ[i]ˣ ≅ C₄ (a²+b²=1)   |   d = -3 ⇒ ℤ[ω]ˣ ≅ C₆ (a²-ab+b²=1)", False),
                ("Cubic ℚ(∛2)", "N(a,b,c) = a³ + 2b³ + 4c³ - 6abc = 1     |     (∛2 - 1)(1 + ∛2 + ∛4) = 1", False),
                ("Hamilton ℍ (4-lane)", "(a₁²+b₁²+c₁²+d₁²)(a₂²+b₂²+c₂²+d₂²) = (a₁a₂-b₁b₂-c₁c₂-d₁d₂)² + …     |     ij = k = -ji", False),
                ("⊥ Sharp Drops", "Pell (2,2,1): N=2≠±1   |   Cubic scale 2: N×2³=8   |   dim 4→8 (𝕆): non-assoc   |   dim 8→16 (𝕊): ZD", True),
            ],
        ),
        (
            "LAYER 3 — SPECTRAL GRAPH THEORY, HOLONOMY & K₄ CENTROID",
            "#be123c", "#fff1f2", "#e11d48",
            [
                ("Path & 2-Edge", "tr(M_{p₁..pₙ₋₁}) = n - 2∑(1/pᵢ) + ∑(1/pᵢpᵢ₊₁)     |     c₁(p,q) = 2pq - 2p - 2q + 1", False),
                ("2-Edge Divisibility", "p ∣ c₁(p,q) ⇔ p ∣ (2q-1) ∧ q ∣ c₁(p,q) ⇔ q ∣ (2p-1)   ⇒   unique {(3,5), (5,3)}", False),
                ("3-Edge Diagonal", "c₁,₄(p,q,r) = 3pqr - 2pq - 2pr - 2qr + p + r   |   p²q ∣ c₁,₄(p,q,p) ⇔ {(3,2),(5,8),(6,5),(7,4),(10,3)}", False),
                ("Tree & Cycle Hol.", "tr(T) = ∑_{v∈V} ∏_{e∋v} (1 - 1/pₑ)     |     Hol(Cₘ) = +1/∏pₑ     |     M_{K₄,64} = (1/4)J₄  (M²=M)", False),
                ("⊥ Non-Cactus", "Diamond K₄-e breaks edge-order invariance (29 ≠ 31, zero-axiom witness)", True),
            ],
        ),
        (
            "LAYER 4 — ZERO-FLOAT PROBABILITY, SIMPLICIAL HOMOLOGY & DISCRETE STRUCTURES",
            "#0f766e", "#f0fdfa", "#0d9488",
            [
                ("Homology on Δ³", "∂₁∘∂₂ = 0,   ∂₂∘∂₃ = 0,   χ(Δ³) = 4 - 6 + 4 - 1 = 1,   χ(∂Δ³) = 4 - 6 + 4 = 2", False),
                ("Markov & Variance", "a · tailMassList(a, xs) ≤ expNumList(xs)     |     0 ≤ Ω·expSqNumList(xs) - E²   (Cauchy-Schwarz)", False),
                ("List Chebyshev", "t² · ∑_{|Ωxᵢ - E| ≥ t} wᵢ  ≤  ∑ wᵢ·(Ωxᵢ - E)²     (∀ xs : List(ℤ×ℤ),  t≥0,  wᵢ≥0;  recovers Δ³)", False),
                ("⊥ Neg Controls", "Unsigned ∂₂∘∂₃ ≠ 0   |   Markov xs=[(2,-1)]: 1 > -2   |   Cheb xs=[(0,2),(0,-3),(4,2)]: Ω=1>0, 1 > -32", True),
            ],
        ),
        (
            "LAYER 5 — #SAT, WMC, RNS/CRT & EXACT BIT-COST",
            "#4338ca", "#eef2ff", "#4f46e5",
            [
                ("DAG vs Tree", "treeVisits(k) = 2^{k+1} - 1   vs.   dagNodes(k) = 3k + 1     (tie at k=2,  strict ∀ k ≥ 3)", False),
                ("Bit-Cost & Suffix", "totalBits ≤ (n · 2ʷ + 1) · b     |     den_red(u) ∣ ∏_{j≥idx} pⱼ     (universal list induction)", False),
                ("CRT Uniqueness", "gcd(m₁,m₂)=1 ∧ a,b < m₁m₂ ∧ a≡b (mod m₁) ∧ a≡b (mod m₂)   ⇒   a = b", False),
                ("C' Zero-Skip", "(xs ++ [0]).foldl(λab.(a+b) mod M, 0) = xs.foldl(λab.(a+b) mod M, 0) mod M", False),
                ("⊥ Guards & Taint", "W ≥ ∏Mⱼ aliases (g.bitCeiling<P_mod)   |   GPU fail_flag∈{1,2,4} rc=4   |   K₁₆ rc=3   |   3-hop taint", True),
            ],
        ),
    ]

    W = 2400
    pad_x = 50
    y = 132
    box_pad = 16
    row_h = 44
    gap = 26

    # Compute total height cleanly
    total_h = y + sum(44 + len(rows) * row_h + box_pad + gap for _, _, _, _, rows in layers) + 30

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{total_h}" viewBox="0 0 {W} {total_h}">',
        f'<rect width="{W}" height="{total_h}" fill="#ffffff"/>',
        f'<text x="{pad_x}" y="54" font-family="DejaVu Sans, sans-serif" font-size="30" font-weight="bold" fill="#0f172a">DTBRCore — Fully Exploded First-Principles Equation Atlas</text>',
        f'<text x="{pad_x}" y="84" font-family="DejaVu Sans, sans-serif" font-size="14" fill="#475569">Every layer expanded to DTBR4 (ℤ⁴), Comp, Iter, Conj, and foldOps · {html.escape(rosetta_path.name)} ({len(rosetta.get("entries", []))} entries) · Lock: {html.escape(manifest_path.name)} ({manifest.get("count", 0)} files)</text>',
        f'<text x="{pad_x}" y="108" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#64748b">Zero Mathlib · Zero sorry · Zero native_decide · Zero floats · Zero RNG · Red rows (⊥) denote kernel-verified negative controls &amp; obstructions</text>',
    ]

    for title, hdr_col, bg, stroke, rows in layers:
        ch = 44 + len(rows) * row_h + box_pad
        parts.append(f'<rect x="{pad_x}" y="{y}" width="{W - 2*pad_x}" height="{ch}" rx="12" fill="{bg}" stroke="{stroke}" stroke-width="2"/>')
        parts.append(f'<rect x="{pad_x}" y="{y}" width="{W - 2*pad_x}" height="38" rx="10" fill="{hdr_col}"/>')
        parts.append(f'<text x="{pad_x + 18}" y="{y + 25}" font-family="DejaVu Sans, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">{html.escape(title)}</text>')
        ry = y + 48
        for label, eq, is_neg in rows:
            row_bg = "#fee2e2" if is_neg else "#ffffff"
            row_st = "#dc2626" if is_neg else "#cbd5e1"
            lbl_col = "#991b1b" if is_neg else hdr_col
            eq_col = "#7f1d1d" if is_neg else "#0f172a"
            dash = ' stroke-dasharray="5,3"' if is_neg else ""
            parts.append(f'<rect x="{pad_x + 14}" y="{ry}" width="{W - 2*pad_x - 28}" height="{row_h - 6}" rx="6" fill="{row_bg}" stroke="{row_st}" stroke-width="1.2"{dash}/>')
            parts.append(f'<text x="{pad_x + 28}" y="{ry + 24}" font-family="DejaVu Sans, sans-serif" font-size="12.5" font-weight="bold" fill="{lbl_col}">{html.escape(label)}</text>')
            parts.append(f'<text x="{pad_x + 285}" y="{ry + 24}" font-family="DejaVu Sans, sans-serif" font-size="13" fill="{eq_col}">{html.escape(eq)}</text>')
            ry += row_h
        y += ch + gap

    parts.append('</svg>')
    svg_str = "\n".join(parts)

    svg_out = BASE_DIR / "dtbr_exploded_equations.svg"
    pdf_out = BASE_DIR / "dtbr_exploded_equations.pdf"
    png_out = BASE_DIR / "dtbr_exploded_equations.png"
    svg_out.write_text(svg_str, encoding="utf-8")
    print(f"EXPLODED_SVG_OK: {svg_out} bytes={svg_out.stat().st_size} sha256={hashlib.sha256(svg_out.read_bytes()).hexdigest()}")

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

    print(f"EXPLODED_PDF_OK: {pdf_out} bytes={pdf_out.stat().st_size} sha256={hashlib.sha256(pdf_out.read_bytes()).hexdigest()}")
    print(f"EXPLODED_PNG_OK: {png_out} bytes={png_out.stat().st_size} sha256={hashlib.sha256(png_out.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
