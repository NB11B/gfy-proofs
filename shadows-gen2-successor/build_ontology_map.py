#!/usr/bin/env python3
"""Auto-populating Semantic Atlas of Verified Mathematics (`build_ontology_map.py`).

Plots the actual mathematical ontology—objects, laws, cross-seam bridges, and
obstruction/no-go boundaries—with four typed semantic morphisms:
  - instantiates  (⊢)  solid slate
  - specializes   (↪)  dashed blue
  - cross-seam    (⇄)  thick violet
  - breaks/no-go  (⊥)  dotted crimson

Reads the latest `dtbr_rosetta_stone_v*.json` and `GLOBAL-MANIFEST-*.json`
for live counts, lock watermarks, and four-lane mathematical readouts.
All SVG text attributes are INLINED (no <defs><style> classes) for crisp
vector PDF and high-res PNG rendering via rsvg-convert / cairosvg / inkscape.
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


def wrap_line(text: str, max_chars: int = 44) -> str:
    s = " ".join(text.split())
    return s if len(s) <= max_chars else s[: max_chars - 1] + "…"


def main() -> int:
    rosetta_path = latest_versioned("dtbr_rosetta_stone_v*.json", r"_v(\d+)_.*\.json$")
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    entries = rosetta.get("entries", [])
    by_id = {e.get("id", ""): e for e in entries}

    # Helper to pull live four-lane snippet if present
    def lane_snip(eid: str, lane: str, fallback: str) -> str:
        e = by_id.get(eid)
        if e and isinstance(e.get("four_lane_readout"), dict):
            v = e["four_lane_readout"].get(lane)
            if v:
                return wrap_line(str(v), 42)
        return fallback

    # 7 Domain clusters: (cluster_id, title, bg, border, [(node_id, title, eq, color, kind, badge)])
    # kind in {"root", "law", "domain", "seam", "barrier"}
    W, H = 2640, 1760
    NW, NH = 320, 108

    nodes: dict[str, tuple[float, float, str, str, str, str, str, str]] = {}
    clusters = [
        # (title, x, y, cw, ch, bg, stroke)
        ("0. ROOT CARRIER & THREE SHARED LAWS (DTBRCore)", 40, 150, 2560, 178, "#f1f5f9", "#64748b"),
        ("1. SYMMETRY & GROUPS", 40, 355, 760, 420, "#eff6ff", "#3b82f6"),
        ("2. NUMBER FIELDS & LOCALIZATION", 830, 355, 840, 420, "#f0fdf4", "#16a34a"),
        ("3. HURWITZ / CAYLEY-DICKSON TOWER", 1700, 355, 900, 420, "#fefce8", "#ca8a04"),
        ("4. DISCRETE MATH, CODES & HOMOLOGY", 40, 805, 810, 455, "#fff1f2", "#e11d48"),
        ("5. PROBABILITY & CONCENTRATION", 880, 805, 810, 455, "#f0fdfa", "#0d9488"),
        ("6. LOGIC, #SAT, WMC & RNS-CRT", 1720, 805, 880, 455, "#eef2ff", "#4f46e5"),
        ("7. SHARP OBSTRUCTIONS & NO-GO BOUNDARIES (⊥)", 40, 1290, 2560, 210, "#fef2f2", "#dc2626"),
        ("8. CROSS-SEAM BRIDGES (⇄) & UNIFIED CAPSTONE", 40, 1530, 2560, 185, "#f5f3ff", "#7c3aed"),
    ]

    def add(nid, x, y, title, eq, l1, l2, fill, kind="domain"):
        nodes[nid] = (x, y, title, eq, l1, l2, fill, kind)

    # Row 0: Root & Laws
    add("dtbr4", 90, 196, "DTBR4  (Δ³ Barycentric Carrier)", "w = (w₀, w₁, w₂, w₃) ∈ ℤ⁴", "alg: Comp, Iter, Conj, foldOps", "rec: VerifiedStratum contract", "#0f172a", "root")
    add("monoid_inv", 590, 196, "MonoidInvariant", "N(x·y) = N(x)·N(y)  ⇒  N(uᵏx)=N(x)", "alg: unit_preserves_norm", "geo: norm-conserving orbits", "#1e293b", "law")
    add("smooth_excl", 1090, 196, "SmoothExclusion", "q prime, q ∉ S  ⇒  q ∤ ∏ pᵢᵉⁱ", "alg: IsEuclidPrime + prodPow", "log: valuation barrier", "#1e293b", "law")
    add("fold_inv", 1590, 196, "FoldInvariant", "∀f ∈ ops, P→Pf  ⇒  P(foldOps ops x)", "alg: TailZero k v preserved", "rec: fold_zero_skip_mod", "#1e293b", "law")
    add("closure_cat", 2090, 196, "ClosureOp & End(DTBR4)", "x ≤ cl(x), cl(cl(x)) = cl(x)", "alg: Comp assoc, id left/right", "rec: foldOps_append functor", "#1e293b", "law")

    # Cluster 1: Symmetry & Groups
    add("s4", 70, 415, "S₄ Coxeter Presentation", "s₁²=s₂²=s₃²=1, braid, (s₁s₂s₃)⁴=1", "alg: swap01, swap12, swap23", "geo: tetrahedron Δ³ symmetries", "#1d4ed8")
    add("d4", 440, 415, "D₄ Dihedral Subgroup", "D₄ ⊂ S₄, order 8", "alg: square symmetries", "geo: face subgroup of Δ³", "#1d4ed8")
    add("grouphom", 70, 560, "GroupHom & Ker Closure", "f(xy)=f(x)f(y) ⇒ ker closed", "alg: parityHom : ℤ → ℤ/2ℤ", "rec: groupHomStratum", "#2563eb")
    add("k4_cent", 440, 560, "K₄ Centroid & Cactus Holonomy", "tr(M)=∑∏(1-1/pₑ), k64=16·J₄", "geo: isolated tr=1 mode", "alg: order-inv on cactus", "#2563eb")

    # Cluster 2: Number Fields & Localization
    add("smooth_loc", 860, 415, "ℤ[1/2, 1/3, 1/5] Localization", "mixMid01(p) barycentric steps", "alg: coprime prime steps", "log: exact denom growth", "#15803d")
    add("pell", 1250, 415, "Pell Units  ℚ(√d)", "u² - d·v² = ±1  (∀ d ∈ ℤ)", "alg: abelian group, inv unique", "geo: hyperbola lattice", "#15803d")
    add("cubic", 860, 560, "Cubic Field  ℚ(∛2)", "a³ + 2b³ + 4c³ - 6abc = 1", "alg: 3-lane DTBR4 encoding", "log: unit 1-∛2 preserves N", "#16a34a")
    add("gcf_dual", 1250, 560, "e/π GCF & Dual Numbers", "ε²=0 chain rule; det=∏(-bᵢ)", "alg: gcf_det_prod_all_prefixes", "rec: dual_chain_rule_assoc", "#16a34a")

    # Cluster 3: Cayley-Dickson / Hurwitz
    add("zi", 1730, 415, "Gaussian  ℤ[i] ≅ C₄", "a² + b² = 1, order-4 rotation", "alg: comm, assoc, no ZD", "geo: square rotation", "#a16207")
    add("zw", 2130, 415, "Eisenstein  ℤ[ω] ≅ C₆", "a² - ab + b² = 1, (a-b, a)", "alg: comm, assoc, no ZD", "geo: hexagonal C₆", "#a16207")
    add("quat", 1730, 560, "Quaternions  ℍ / Q₈", "Euler 4-square, all 4 lanes live", "alg: assoc, NON-comm", "geo: 3-sphere rotations", "#b45309")
    add("oct_sed", 2130, 560, "Octonions 𝕆 & Sedenions 𝕊", "Cayley-Dickson dim 8 → 16", "alg: 𝕆 non-assoc, 𝕊 has ZD", "rec: Hurwitz sharpness", "#b45309")

    # Cluster 4: Discrete Math, Codes & Homology
    add("comb_php", 70, 865, "Combinatorics: PIE & PHP", "PHP(3→2): no inj Fin 3→Fin 2", "alg: incl_excl_2 / incl_excl_3", "rec: phpStratum", "#be123c")
    add("codes", 440, 865, "Codes: Hamming & RS(𝔽₇)", "Hamming(7,4); RS 343/343 exact", "alg: Fermat, CRT ℤ/15ℤ", "rec: 1-symbol corruption", "#be123c")
    add("homology", 70, 1010, "Simplicial Homology on Δ³", "d₁∘d₂ = 0,  d₂∘d₃ = 0", "geo: χ(Δ³)=1, χ(∂Δ³)=2", "alg: oriented ℤ boundaries", "#e11d48")
    add("dfa_mat", 440, 1010, "Parity DFA & Cayley-Hamilton", "2×2 & 3×3 CH; even-ones DFA", "alg: dfa_append_state", "rec: mat2_det_mul, tr add", "#e11d48")

    # Cluster 5: Probability & Concentration
    add("markov_v", 910, 865, "Δ³ Markov & Variance ≥ 0", "a·tailMass ≤ expNum; Var ≥ 0", "alg: Lagrange 4-lane proof", "geo: zero-float simplex Δ³", "#0f766e")
    add("cheb4", 1290, 865, "Δ³ Chebyshev (4-lane)", "t²·chebTail ≤ chebRhs", "alg: cleared-denom ℤ", "rec: chebyshevStratum", "#0f766e")
    add("cheb_list", 910, 1010, "List Chebyshev (Universal)", "∀ xs : List (ℤ×ℤ), w≥0", "alg: recovers Δ³ as instance", "rec: chebyshev_dtbr4_via_list", "#0d9488")
    add("prob_list", 1290, 1010, "List Markov & Variance", "Cauchy-Schwarz on List (ℤ×ℤ)", "alg: recovers Δ³ Markov", "log: " + lane_snip("prob_list_markov_variance_and_rns_dag_neg_1000", "log_scale", "3/3 depth checks rejected"), "#0d9488")

    # Cluster 6: Logic, #SAT, WMC & RNS-CRT
    add("res_dimacs", 1750, 865, "Resolution & DIMACS CNF", "unsat: 0 % M = 0 ∀ M", "alg: sound resolution", "rec: dimacsStratum", "#4338ca")
    add("wdag", 2150, 865, "WeightedDAG & Frontier", "bits ≤ (n·2ʷ + 1)·d", "log: tw=2 poly vs 59.2×", "rec: suffix-prod divisibility", "#4338ca")
    add("rns_crt", 1750, 1010, "RNS / CRT (32-Prime ~992b)", "∏Mⱼ > W ⇒ unique mod ∏Mⱼ", "log: grid_18×18 (174 digits)", "rec: k_min=19 threshold", "#4f46e5")
    add("gpu_cprime", 2150, 1010, "C' GPU Solver (wp6189)", "zero-skip + id-skip + fail_flag", "log: 960 zero / 5056 id skips", "rec: 32-prime exact parity", "#4f46e5")

    # Cluster 7: Sharp Obstructions & No-Go Boundaries
    barriers = [
        ("bar_32", 70, 1345, "⊥  3 ∤ 2ᵏ  &  5 ∤ 2ᵃ3ᵇ", "blocks ℤ[1/2] from 1/3", "SmoothExclusion", "#991b1b"),
        ("bar_cd", 465, 1345, "⊥  𝕆 Non-Assoc / 𝕊 ZD", "dim 4→8 & 8→16 drop laws", "zero-axiom witnesses", "#991b1b"),
        ("bar_cantor", 860, 1345, "⊥  Cantor Diagonalization", "UNDECIDED_BUDGET wall", "no finite list covers all", "#991b1b"),
        ("bar_php", 1255, 1345, "⊥  PHP(3,2) UNSAT", "0 collision-free assigns", "gpu = 0 == cpu = 0", "#991b1b"),
        ("bar_negw", 1650, 1345, "⊥  Neg Weight Breaks Prob", "[(0,2),(0,-3),(4,2)]: 1>-32", "Ω = 1 > 0 still fails!", "#991b1b"),
        ("bar_alias", 2045, 1345, "⊥  RNS Alias / fail_flag", "W ≥ ∏Mⱼ aliases; bits 1,2,4", "rc=4 on corrupt residue", "#991b1b"),
    ]
    for bid, bx, by, bt, be, bl, bf in barriers:
        add(bid, bx, by, bt, be, bl, "", bf, "barrier")

    # Cluster 8: Cross-Seam Bridges & Final Capstone
    add("seam1", 70, 1575, "⇄  SeamCombDIMACS", "PHP(3→2) ⇄ DIMACS UNSAT", "2080385f…", "", "#6d28d9", "seam")
    add("seam2", 520, 1575, "⇄  SeamHomologyProb", "∂²=0 ⇄ Markov+Var on Δ³", "61ffdea5…", "", "#6d28d9", "seam")
    add("seam3", 970, 1575, "⇄  SeamLatticeDFA", "ClosureOp ⇄ End/DFA functor", "3b351b1c…", "", "#6d28d9", "seam")
    add("seam4", 1420, 1575, "⇄  SeamRNSWeightedDAG", "CRT unique ⇄ DAG bit ceiling", "74006978…", "", "#6d28d9", "seam")
    add("cap25", 1900, 1575, "★  MonographSpineCapstone25", "30 modules · 23 VerifiedStratum", "bc39939a… · zero sorry", "single #print axioms audit", "#b45309", "capstone")

    # Semantic edges: (src, dst, kind)
    # kind in {"inst", "spec", "seam", "obs"}
    edges = [
        # Instantiates (⊢)
        ("pell", "monoid_inv", "inst"),
        ("cubic", "monoid_inv", "inst"),
        ("zi", "monoid_inv", "inst"),
        ("zw", "monoid_inv", "inst"),
        ("quat", "monoid_inv", "inst"),
        ("smooth_loc", "smooth_excl", "inst"),
        ("rns_crt", "smooth_excl", "inst"),
        ("gpu_cprime", "fold_inv", "inst"),
        ("dfa_mat", "closure_cat", "inst"),
        ("s4", "dtbr4", "inst"),
        ("homology", "dtbr4", "inst"),
        ("markov_v", "dtbr4", "inst"),
        ("cheb4", "dtbr4", "inst"),
        # Specializes (↪)
        ("d4", "s4", "spec"),
        ("zi", "pell", "spec"),
        ("zw", "zi", "spec"),
        ("quat", "zw", "spec"),
        ("oct_sed", "quat", "spec"),
        ("cheb4", "cheb_list", "spec"),
        ("markov_v", "prob_list", "spec"),
        ("prob_list", "cheb_list", "spec"),
        ("wdag", "gpu_cprime", "spec"),
        ("res_dimacs", "gpu_cprime", "spec"),
        ("rns_crt", "gpu_cprime", "spec"),
        # Cross-seam bridges (⇄)
        ("comb_php", "seam1", "seam"), ("res_dimacs", "seam1", "seam"),
        ("homology", "seam2", "seam"), ("markov_v", "seam2", "seam"),
        ("closure_cat", "seam3", "seam"), ("dfa_mat", "seam3", "seam"),
        ("rns_crt", "seam4", "seam"), ("wdag", "seam4", "seam"),
        ("seam1", "cap25", "seam"), ("seam2", "cap25", "seam"),
        ("seam3", "cap25", "seam"), ("seam4", "cap25", "seam"),
        # Obstructions / breaks (⊥)
        ("smooth_loc", "bar_32", "obs"),
        ("oct_sed", "bar_cd", "obs"),
        ("comb_php", "bar_php", "obs"),
        ("cheb_list", "bar_negw", "obs"),
        ("prob_list", "bar_negw", "obs"),
        ("rns_crt", "bar_alias", "obs"),
        ("gpu_cprime", "bar_alias", "obs"),
    ]

    def center(nid):
        x, y, _, _, _, _, _, kind = nodes[nid]
        w = 340 if kind == "root" else (460 if kind == "capstone" else (380 if kind == "seam" else (360 if kind == "barrier" else NW)))
        h = 92 if kind == "barrier" else (112 if kind in ("seam", "capstone") else NH)
        return (x + w / 2, y + h / 2, w, h)

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        # Header
        f'<text x="40" y="54" font-family="DejaVu Sans, sans-serif" font-size="30" font-weight="800" fill="#0f172a">DTBRCore — Semantic Atlas of Verified Mathematics</text>',
        f'<text x="40" y="84" font-family="DejaVu Sans, sans-serif" font-size="14" fill="#475569">Objects, Laws, Specializations, Cross-Seam Bridges &amp; Sharp No-Go Boundaries · {html.escape(rosetta_path.name)} ({len(entries)} canonical entries) · Lock: {html.escape(manifest_path.name)} ({manifest.get("count", 0)} files)</text>',
        # Semantic edge legend (all inline!)
        '<g transform="translate(40, 102)">',
        '<line x1="0" y1="12" x2="42" y2="12" stroke="#475569" stroke-width="2"/>',
        '<text x="50" y="17" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="700" fill="#334155">⊢ Instantiates</text>',
        '<line x1="190" y1="12" x2="232" y2="12" stroke="#2563eb" stroke-width="2.2" stroke-dasharray="7,4"/>',
        '<text x="240" y="17" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="700" fill="#1d4ed8">↪ Specializes / Extends</text>',
        '<line x1="440" y1="12" x2="482" y2="12" stroke="#7c3aed" stroke-width="3.2"/>',
        '<text x="490" y="17" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="700" fill="#6d28d9">⇄ Cross-Seam Bridge</text>',
        '<line x1="680" y1="12" x2="722" y2="12" stroke="#dc2626" stroke-width="2.4" stroke-dasharray="3,4"/>',
        '<text x="730" y="17" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="700" fill="#991b1b">⊥ Breaks / Obstruction</text>',
        '<text x="960" y="17" font-family="DejaVu Sans, sans-serif" font-size="12" fill="#64748b">Zero Mathlib · Zero sorry · Zero native_decide · Zero floats · Zero RNG</text>',
        '</g>',
    ]

    # Cluster background boxes
    for ctitle, cx, cy, cw, ch, bg, stroke in clusters:
        parts.append(f'<rect x="{cx}" y="{cy}" width="{cw}" height="{ch}" rx="12" fill="{bg}" stroke="{stroke}" stroke-width="1.6"/>')
        parts.append(f'<text x="{cx + 16}" y="{cy + 26}" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="800" fill="{stroke}">{html.escape(ctitle)}</text>')

    # Semantic edges (behind node cards)
    style_map = {
        "inst": ("#475569", "1.6", "", "0.55"),
        "spec": ("#2563eb", "2.0", "7,4", "0.70"),
        "seam": ("#7c3aed", "3.0", "", "0.78"),
        "obs": ("#dc2626", "2.2", "3,4", "0.80"),
    }
    for src, dst, kind in edges:
        x1, y1, _, _ = center(src)
        x2, y2, _, _ = center(dst)
        col, sw, dash, op = style_map[kind]
        da = f' stroke-dasharray="{dash}"' if dash else ""
        my = (y1 + y2) / 2
        parts.append(
            f'<path d="M {x1:.1f} {y1:.1f} C {x1:.1f} {my:.1f}, {x2:.1f} {my:.1f}, {x2:.1f} {y2:.1f}" '
            f'fill="none" stroke="{col}" stroke-width="{sw}" stroke-opacity="{op}"{da}/>'
        )

    # Nodes (with inline text attrs + four-lane micro-readout)
    for nid, (x, y, title, eq, l1, l2, fill, kind) in nodes.items():
        _, _, w, h = center(nid)
        stroke = "#ffffff" if kind != "barrier" else "#fecaca"
        da = ' stroke-dasharray="5,3"' if kind == "barrier" else ""
        parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w}" height="{h}" rx="9" fill="{fill}" stroke="{stroke}" stroke-width="1.8"{da}/>')
        parts.append(f'<text x="{x + 12:.1f}" y="{y + 24:.1f}" font-family="DejaVu Sans, sans-serif" font-size="13.5" font-weight="800" fill="#ffffff">{html.escape(title)}</text>')
        parts.append(f'<text x="{x + 12:.1f}" y="{y + 46:.1f}" font-family="DejaVu Sans, sans-serif" font-size="11.5" font-weight="600" fill="#f1f5f9">{html.escape(eq)}</text>')
        if l1:
            parts.append(f'<text x="{x + 12:.1f}" y="{y + 68:.1f}" font-family="DejaVu Sans, sans-serif" font-size="10.2" fill="#e2e8f0">{html.escape(l1)}</text>')
        if l2:
            parts.append(f'<text x="{x + 12:.1f}" y="{y + 86:.1f}" font-family="DejaVu Sans, sans-serif" font-size="10.2" fill="#cbd5e1">{html.escape(l2)}</text>')

    parts.append('</svg>')
    svg_str = "\n".join(parts)

    svg_out = BASE_DIR / "dtbr_ontology_map.svg"
    pdf_out = BASE_DIR / "dtbr_ontology_map.pdf"
    png_out = BASE_DIR / "dtbr_ontology_map.png"
    svg_out.write_text(svg_str, encoding="utf-8")
    print(f"ONTOLOGY_SVG_OK: {svg_out} bytes={svg_out.stat().st_size} sha256={hashlib.sha256(svg_out.read_bytes()).hexdigest()}")

    if shutil.which("rsvg-convert"):
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(pdf_out), str(svg_out)], check=True)
        subprocess.run(["rsvg-convert", "-z", "2.0", "-o", str(png_out), str(svg_out)], check=True)
    elif shutil.which("inkscape"):
        subprocess.run(["inkscape", str(svg_out), "--export-type=pdf", f"--export-filename={pdf_out}"], check=True)
        subprocess.run(["inkscape", str(svg_out), "--export-type=png", "--export-dpi=180", f"--export-filename={png_out}"], check=True)
    else:
        try:
            import cairosvg  # type: ignore
            cairosvg.svg2pdf(bytestring=svg_str.encode("utf-8"), write_to=str(pdf_out))
            cairosvg.svg2png(bytestring=svg_str.encode("utf-8"), write_to=str(png_out), scale=2.0)
        except ImportError:
            print("No SVG renderer found.")
            return 1

    print(f"ONTOLOGY_PDF_OK: {pdf_out} bytes={pdf_out.stat().st_size} sha256={hashlib.sha256(pdf_out.read_bytes()).hexdigest()}")
    print(f"ONTOLOGY_PNG_OK: {png_out} bytes={png_out.stat().st_size} sha256={hashlib.sha256(png_out.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
