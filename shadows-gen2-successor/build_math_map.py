#!/usr/bin/env python3
"""Auto-populating visual map of mathematics for the DTBRCore spine.

Reads the latest `dtbr_spine_import_dag_v*.json`, `dtbr_rosetta_stone_v*.json`,
and `GLOBAL-MANIFEST-*.json`, lays out a deterministic layered SVG (zero RNG),
and exports `dtbr_math_map.svg`, vector `dtbr_math_map.pdf`, and high-res `dtbr_math_map.png`.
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
from collections import defaultdict

BASE_DIR = pathlib.Path(__file__).resolve().parent


def latest_versioned(pattern: str, regex: str) -> pathlib.Path:
    candidates = []
    for path in glob.glob(str(BASE_DIR / pattern)):
        m = re.search(regex, os.path.basename(path))
        if m:
            candidates.append((int(m.group(1)), pathlib.Path(path)))
    if not candidates:
        raise FileNotFoundError(f"No files matching {pattern}")
    candidates.sort(key=lambda x: x[0])
    return candidates[-1][1]


def domain_color(name: str) -> str:
    if name == "DTBRCore":
        return "#1e293b"  # slate root
    if name.startswith("Seam"):
        return "#7c3aed"  # violet cross-seam bridges
    if "Capstone" in name or "Master" in name:
        return "#b45309"  # amber capstones
    if any(k in name for k in ("Probability", "Chebyshev")):
        return "#0f766e"  # teal probability/concentration
    if any(k in name for k in ("Homology", "Tetrahedron")):
        return "#be123c"  # crimson geometry/homology
    if any(k in name for k in ("RNS", "DIMACS", "WeightedDAG", "Logic", "ReedSolomon")):
        return "#1d4ed8"  # blue computation/codes/RNS
    return "#334155"      # cool slate for algebra/combinatorics/order


def build_svg(dag: dict, sha_map: dict[str, str], manifest_name: str, rosetta_name: str, rosetta_entries: int) -> str:
    node_names: list[str] = list(dag.get("topo_order") or dag.get("modules") or [])
    edges: list[list[str]] = dag.get("edges", [])
    mod_sha: dict[str, str] = dag.get("module_sha256", {})

    adj: dict[str, list[str]] = defaultdict(list)
    for e in edges:
        src, dst = (e["from"], e["to"]) if isinstance(e, dict) else (e[0], e[1])
        adj[src].append(dst)

    node_depth: dict[str, int] = {nm: 0 for nm in node_names}
    for _ in range(len(node_names)):
        for src, dsts in adj.items():
            for dst in dsts:
                if node_depth.get(dst, 0) <= node_depth.get(src, 0):
                    node_depth[dst] = node_depth.get(src, 0) + 1

    layers: dict[int, list[str]] = defaultdict(list)
    for nm in sorted(set(node_names)):
        layers[node_depth.get(nm, 0)].append(nm)

    node_w, node_h = 260, 62
    col_gap, row_gap = 110, 24
    pad_x, pad_y = 60, 118

    max_depth = max(layers.keys()) if layers else 0
    max_rows = max(len(v) for v in layers.values()) if layers else 1
    width = pad_x * 2 + (max_depth + 1) * node_w + max_depth * col_gap
    height = pad_y + 72 + max_rows * node_h + max(0, max_rows - 1) * row_gap

    pos: dict[str, tuple[float, float]] = {}
    for d in sorted(layers.keys()):
        col_nodes = layers[d]
        col_h = len(col_nodes) * node_h + max(0, len(col_nodes) - 1) * row_gap
        start_y = pad_y + (height - pad_y - 72 - col_h) / 2
        x = pad_x + d * (node_w + col_gap)
        for i, nm in enumerate(col_nodes):
            pos[nm] = (x, start_y + i * (node_h + row_gap))

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">',
        f'<rect width="{width}" height="{height}" fill="#f8fafc"/>',
        f'<text x="{pad_x}" y="48" font-family="DejaVu Sans, sans-serif" font-size="26" font-weight="bold" fill="#0f172a">DTBRCore Unified Map of Mathematics</text>',
        f'<text x="{pad_x}" y="74" font-family="DejaVu Sans, sans-serif" font-size="13" fill="#475569">Auto-generated from {len(node_names)} Lean 4.37.1 .olean modules, {len(edges)} real import edges (max depth {max_depth}) · Lock: {html.escape(manifest_name)} · {html.escape(rosetta_name)} ({rosetta_entries} entries)</text>',
        # Legend strip (all inline attrs)
        f'<g transform="translate({pad_x}, 88)">'
        '<rect x="0" y="0" width="12" height="12" rx="3" fill="#1e293b"/><text x="18" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Root</text>'
        '<rect x="70" y="0" width="12" height="12" rx="3" fill="#334155"/><text x="88" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Algebra / Order / Comb</text>'
        '<rect x="240" y="0" width="12" height="12" rx="3" fill="#1d4ed8"/><text x="258" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">RNS / Logic / Codes / DAG</text>'
        '<rect x="435" y="0" width="12" height="12" rx="3" fill="#be123c"/><text x="453" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Geometry / Homology</text>'
        '<rect x="600" y="0" width="12" height="12" rx="3" fill="#0f766e"/><text x="618" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Probability / Chebyshev</text>'
        '<rect x="780" y="0" width="12" height="12" rx="3" fill="#7c3aed"/><text x="798" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Cross-Seam Bridges</text>'
        '<rect x="935" y="0" width="12" height="12" rx="3" fill="#b45309"/><text x="953" y="10" font-family="DejaVu Sans, sans-serif" font-size="11" fill="#334155">Capstones</text>'
        '</g>',
    ]

    for e in edges:
        src, dst = (e["from"], e["to"]) if isinstance(e, dict) else (e[0], e[1])
        if src in pos and dst in pos:
            x1, y1 = pos[src][0] + node_w, pos[src][1] + node_h / 2
            x2, y2 = pos[dst][0], pos[dst][1] + node_h / 2
            cx = (x1 + x2) / 2
            parts.append(f'<path fill="none" stroke="#64748b" stroke-width="1.3" stroke-opacity="0.38" d="M {x1:.1f} {y1:.1f} C {cx:.1f} {y1:.1f}, {cx:.1f} {y2:.1f}, {x2:.1f} {y2:.1f}"/>')

    for nm, (x, y) in pos.items():
        fill = domain_color(nm)
        sha = (mod_sha.get(nm) or sha_map.get(f"{nm}.lean") or "—")[:10]
        parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{node_w}" height="{node_h}" rx="8" fill="{fill}"/>')
        parts.append(f'<text x="{x + 12:.1f}" y="{y + 26:.1f}" font-family="DejaVu Sans, sans-serif" font-size="13" font-weight="bold" fill="#ffffff">{html.escape(nm)}</text>')
        parts.append(f'<text x="{x + 12:.1f}" y="{y + 46:.1f}" font-family="DejaVu Sans, sans-serif" font-size="10" fill="#e2e8f0">depth {node_depth.get(nm, 0)} · sha256 {sha}</text>')

    parts.append('</svg>')
    return "\n".join(parts)


def main() -> int:
    dag_path = latest_versioned("dtbr_spine_import_dag_v*.json", r"_v(\d+)\.json$")
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    rosetta_path = latest_versioned("dtbr_rosetta_stone_v*.json", r"_v(\d+)_.*\.json$")

    dag = json.loads(dag_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))

    sha_map = {os.path.basename(entry["path"]): entry["sha256"] for entry in manifest.get("files", [])}
    svg_str = build_svg(dag, sha_map, manifest_path.name, rosetta_path.name, len(rosetta.get("entries", [])))

    svg_out = BASE_DIR / "dtbr_math_map.svg"
    pdf_out = BASE_DIR / "dtbr_math_map.pdf"
    png_out = BASE_DIR / "dtbr_math_map.png"
    svg_out.write_text(svg_str, encoding="utf-8")
    print(f"SVG_OK: {svg_out} bytes={svg_out.stat().st_size} sha256={hashlib.sha256(svg_out.read_bytes()).hexdigest()}")

    pdf_done = png_done = False
    try:
        import cairosvg  # type: ignore
        cairosvg.svg2pdf(bytestring=svg_str.encode("utf-8"), write_to=str(pdf_out))
        cairosvg.svg2png(bytestring=svg_str.encode("utf-8"), write_to=str(png_out), scale=2.5)
        pdf_done = png_done = True
    except ImportError:
        pass

    if not pdf_done and shutil.which("rsvg-convert"):
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(pdf_out), str(svg_out)], check=True)
        pdf_done = True
    if not png_done and shutil.which("rsvg-convert"):
        subprocess.run(["rsvg-convert", "-z", "2.0", "-o", str(png_out), str(svg_out)], check=True)
        png_done = True
    if not pdf_done and shutil.which("inkscape"):
        subprocess.run(["inkscape", str(svg_out), "--export-type=pdf", f"--export-filename={pdf_out}"], check=True)
        pdf_done = True
    if not png_done and shutil.which("inkscape"):
        subprocess.run(["inkscape", str(svg_out), "--export-type=png", "--export-dpi=200", f"--export-filename={png_out}"], check=True)
        png_done = True

    if pdf_done:
        print(f"PDF_OK: {pdf_out} bytes={pdf_out.stat().st_size} sha256={hashlib.sha256(pdf_out.read_bytes()).hexdigest()}")
    else:
        print("PDF_SKIP: install cairosvg or librsvg (rsvg-convert) or inkscape")
    if png_done:
        print(f"PNG_OK: {png_out} bytes={png_out.stat().st_size} sha256={hashlib.sha256(png_out.read_bytes()).hexdigest()}")
    else:
        print("PNG_SKIP: install cairosvg or librsvg (rsvg-convert) or inkscape")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
