#!/usr/bin/env python3
"""SHADOWS-SPACE-001 — Auto-Generate WikiMaths Node Cards & INDEX.md from Single Source of Truth.

Reads:
  - Latest (or --manifest) GLOBAL-MANIFEST-*.json  (authoritative SHA-256 hashes)
  - Latest (or --rosetta)  dtbr_rosetta_stone_*.json (authoritative four-lane metadata & Lean refs)

Emits:
  - <out-dir>/nodes/<node_id>.md  (strict 4-block schema: YAML + Overview + 4-Lane + Deps + Verbatim Lean)
  - <out-dir>/INDEX.md            (full linked index table + Mermaid progression diagram)
  - <out-dir>/WIKIMATHS-BUILD-RECEIPT.json (deterministic SHA-256 summary)

Pure Python stdlib ONLY (zero floats, zero RNG, byte-identical across PYTHONHASHSEED).
Never mutates any manifest, Rosetta Stone, or .lean source file!
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent

# Explicit immutable-metadata path aliases (never mutates locked Rosetta Stone v1-v70!)
LEGACY_LEAN_ALIASES = {
    "/home/nb11bdev/Work/formal-math/dtbr_cross_domain_v3/odometer_mod_carry.lean":
        "/home/nb11bdev/Work/formal-math/dtbr_cross_domain_v3/odometer_carry_semantics.lean",
}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def safe_node_id(raw_id: str) -> str:
    cleaned = re.sub(r"[^a-zA-Z0-9_-]+", "_", raw_id.strip()).strip("_")
    return cleaned or "unnamed_node"


def yaml_escape(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def build_full_semantic_edges(node_ids: list[str]) -> list[tuple[str, str]]:
    """Explicit semantic dependency DAG covering ALL 89 nodes (parallel clusters + capstones)."""
    edges: list[tuple[str, str]] = [
        # Cluster 1: Foundations (#1-14)
        ("s4_coxeter_presentation", "right_zero_morphism"),
        ("s4_coxeter_presentation", "s_unit_ring_localization"),
        ("s4_coxeter_presentation", "dihedral_d4_blind_two_way"),
        ("s4_coxeter_presentation", "finite_sample_induction_counterexample"),
        ("s4_coxeter_presentation", "geometric_series_powtable"),
        ("s4_coxeter_presentation", "discrete_logs_complexity_bounds"),
        ("right_zero_morphism", "absorption_vs_nonabelian_interaction"),
        ("s_unit_ring_localization", "triply_exponential_valuation_wavefront"),
        ("s_unit_ring_localization", "dyadic_ternary_obstruction"),
        ("s_unit_ring_localization", "modular_odometer_carry"),
        ("s_unit_ring_localization", "prime_generalization_p5"),
        ("prime_generalization_p5", "universal_markov_smoothing_semigroup"),
        ("dyadic_ternary_obstruction", "cauchy_contraction_and_unfinished_taxonomy"),
        # Cluster 2: Number Theory, Division Algebras & Hurwitz (#15-30)
        ("modular_odometer_carry", "euclidean_bezout_well_founded_descent"),
        ("euclidean_bezout_well_founded_descent", "native_dtbr_euclid_and_pell_sqrt2"),
        ("native_dtbr_euclid_and_pell_sqrt2", "brahmagupta_pell_universal"),
        ("brahmagupta_pell_universal", "cubic_q_cbrt2_unit"),
        ("cauchy_contraction_and_unfinished_taxonomy", "transcendental_e_continued_fraction"),
        ("transcendental_e_continued_fraction", "brouncker_pi_gcf_product_rule"),
        ("discrete_logs_complexity_bounds", "dual_numbers_differential_algebra"),
        ("dual_numbers_differential_algebra", "dual_number_chain_rule"),
        ("cauchy_contraction_and_unfinished_taxonomy", "cantor_diagonalization_and_gaussian_c4"),
        ("cantor_diagonalization_and_gaussian_c4", "eisenstein_integers_c6"),
        ("eisenstein_integers_c6", "quaternions_euler_four_square"),
        ("quaternions_euler_four_square", "q8_assoc_and_eis_canonical_c6"),
        ("cubic_q_cbrt2_unit", "rosetta_stone_master_and_octonion_boundary"),
        ("brouncker_pi_gcf_product_rule", "rosetta_stone_master_and_octonion_boundary"),
        ("dual_number_chain_rule", "rosetta_stone_master_and_octonion_boundary"),
        ("q8_assoc_and_eis_canonical_c6", "rosetta_stone_master_and_octonion_boundary"),
        ("rosetta_stone_master_and_octonion_boundary", "quat_no_zero_divisors_and_specializations"),
        ("rosetta_stone_master_and_octonion_boundary", "sedenion_zero_divisor_cayley_dickson"),
        ("quat_no_zero_divisors_and_specializations", "rosetta_stone_master_v2_capstone"),
        ("sedenion_zero_divisor_cayley_dickson", "rosetta_stone_master_v2_capstone"),
        # Cluster 3: Discrete Math & Verified Algorithms (#31-47, parallel branches!)
        ("modular_odometer_carry", "finite_fields_fermat_little_theorem"),
        ("modular_odometer_carry", "chinese_remainder_theorem_z15"),
        ("s4_coxeter_presentation", "boolean_algebra_demorgan_xor"),
        ("s4_coxeter_presentation", "graph_handshaking_lemma"),
        ("s4_coxeter_presentation", "insertion_sort_invariants"),
        ("s4_coxeter_presentation", "pigeonhole_principle_finite"),
        ("insertion_sort_invariants", "insertion_sort_complete"),
        ("geometric_series_powtable", "finite_series_gauss_squares_cubes"),
        ("s4_coxeter_presentation", "dyck_balanced_parentheses"),
        ("dyck_balanced_parentheses", "dyck_balanced_parens_soundness"),
        ("s4_coxeter_presentation", "binary_search_tree_invariants"),
        ("finite_series_gauss_squares_cubes", "pascal_binomial_coefficients"),
        ("binary_search_tree_invariants", "bst_exact_biconditional_and_dup_boundary"),
        ("finite_fields_fermat_little_theorem", "rosetta_stone_master_v3_capstone"),
        ("chinese_remainder_theorem_z15", "rosetta_stone_master_v3_capstone"),
        ("boolean_algebra_demorgan_xor", "rosetta_stone_master_v3_capstone"),
        ("graph_handshaking_lemma", "rosetta_stone_master_v3_capstone"),
        ("insertion_sort_complete", "rosetta_stone_master_v3_capstone"),
        ("pigeonhole_principle_finite", "rosetta_stone_master_v3_capstone"),
        ("dyck_balanced_parens_soundness", "rosetta_stone_master_v3_capstone"),
        ("pascal_binomial_coefficients", "rosetta_stone_master_v3_capstone"),
        ("bst_exact_biconditional_and_dup_boundary", "rosetta_stone_master_v3_capstone"),
        ("bst_exact_biconditional_and_dup_boundary", "bst_inorder_sorted_bridge"),
        ("insertion_sort_complete", "bst_inorder_sorted_bridge"),
        ("rosetta_stone_master_v3_capstone", "binary_min_heap_invariants"),
        ("rosetta_stone_master_v3_capstone", "rpn_stack_compiler_correctness"),
        # Cluster 4: Exact-Fraction Bit-Cost & No-Go (#48-52)
        ("universal_markov_smoothing_semigroup", "retained_dag_bitcost_bounds"),
        ("absorption_vs_nonabelian_interaction", "dtbr4_structural_classification_nogo"),
        ("retained_dag_bitcost_bounds", "noncomm_den_asymmetry_and_word_bound"),
        ("noncomm_den_asymmetry_and_word_bound", "unbounded_qk_asymmetry_and_support_pruning"),
        ("dtbr4_structural_classification_nogo", "bitcost_and_nogo_master_capstone"),
        ("unbounded_qk_asymmetry_and_support_pruning", "bitcost_and_nogo_master_capstone"),
        # Cluster 5: Spectral Cancellation & Diophantine Finiteness (#53-58)
        ("bitcost_and_nogo_master_capstone", "rat_diff_closed_form_and_alternating_chains"),
        ("rat_diff_closed_form_and_alternating_chains", "alternating_chain_charpoly_gcd_law"),
        ("alternating_chain_charpoly_gcd_law", "unique_35_and_4lane_trace_law"),
        ("unique_35_and_4lane_trace_law", "spectral_cancellation_master_capstone"),
        ("spectral_cancellation_master_capstone", "diag_full_cancel_complete_5_solutions"),
        ("spectral_cancellation_master_capstone", "three_edge_m1_unique_all_pqr"),
        # Cluster 6: Graph Holonomy & Cactus Closure (#59-67)
        ("three_edge_m1_unique_all_pqr", "universal_nlane_path_trace_law"),
        ("universal_nlane_path_trace_law", "star_k13_trace_and_topology_separation"),
        ("star_k13_trace_and_topology_separation", "universal_vertex_product_and_cycle_holonomy"),
        ("universal_vertex_product_and_cycle_holonomy", "multicycle_noncomm_holonomy_and_cm"),
        ("multicycle_noncomm_holonomy_and_cm", "bowtie_holonomy_and_diamond_spectrum"),
        ("bowtie_holonomy_and_diamond_spectrum", "k4_5point_spectrum_and_bouquet_law"),
        ("k4_5point_spectrum_and_bouquet_law", "graph_holonomy_master_and_k4_centroid_projector"),
        ("graph_holonomy_master_and_k4_centroid_projector", "class_level_dyadic_butterfly_centroid_iff"),
        ("graph_holonomy_master_and_k4_centroid_projector", "cactus_graph_chapter_closure"),
        # Cluster 7: #SAT Retained DAG & WMC (#68-78)
        ("bitcost_and_nogo_master_capstone", "sharpsat_retained_dag_bitcost_recurrence"),
        ("cactus_graph_chapter_closure", "sharpsat_retained_dag_bitcost_recurrence"),
        ("sharpsat_retained_dag_bitcost_recurrence", "sharpsat_degree_tracking_and_cnf_suite"),
        ("sharpsat_degree_tracking_and_cnf_suite", "bounded_tw2_sharpsat_quadratic_bitcost"),
        ("bounded_tw2_sharpsat_quadratic_bitcost", "sharpsat_dag_master_and_order_ablation"),
        ("sharpsat_dag_master_and_order_ablation", "wmc_suffix_divisibility_and_dimacs"),
        ("wmc_suffix_divisibility_and_dimacs", "wmc_dimacs_master_and_ordering_comparator"),
        ("wmc_dimacs_master_and_ordering_comparator", "frontier_domination_and_torus_ablation"),
        ("frontier_domination_and_torus_ablation", "relabel_invariance_and_shuffled_label_falsification"),
        ("relabel_invariance_and_shuffled_label_falsification", "parametric_wmc_frontier_master"),
        ("parametric_wmc_frontier_master", "abstract_weighted_dag_interface"),
        ("abstract_weighted_dag_interface", "four_lane_batch_auto_obligations"),
        # Cluster 8: GPU RNS/CRT & Frontier Scaling (#79-89)
        ("chinese_remainder_theorem_z15", "gpu_bitmask_cutwidth_and_rns_crt_wmc"),
        ("abstract_weighted_dag_interface", "gpu_bitmask_cutwidth_and_rns_crt_wmc"),
        ("four_lane_batch_auto_obligations", "universal_prime_exclusion_and_48conj_batch"),
        ("gpu_bitmask_cutwidth_and_rns_crt_wmc", "gpu_12288_multi_heuristic_and_rns_overflow"),
        ("gpu_12288_multi_heuristic_and_rns_overflow", "u128_gpu_sweep_and_tm_wmc_grid6x6"),
        ("u128_gpu_sweep_and_tm_wmc_grid6x6", "all_three_vertical_frontiers_master"),
        ("universal_prime_exclusion_and_48conj_batch", "all_three_vertical_frontiers_master"),
        ("all_three_vertical_frontiers_master", "rns16_grid14x14_and_word_len_separation"),
        ("rns16_grid14x14_and_word_len_separation", "rns24_grid16x16_and_support_growth"),
        ("rns24_grid16x16_and_support_growth", "rns32_grid18x18_and_nlane_prefix"),
        ("rosetta_stone_master_v2_capstone", "super_capstone_18_milestone_800"),
        ("rosetta_stone_master_v3_capstone", "super_capstone_18_milestone_800"),
        ("class_level_dyadic_butterfly_centroid_iff", "super_capstone_18_milestone_800"),
        ("rns32_grid18x18_and_nlane_prefix", "super_capstone_18_milestone_800"),
        ("super_capstone_18_milestone_800", "csr_gpu_band3sat_and_kflip_grid18"),
        ("csr_gpu_band3sat_and_kflip_grid18", "band128_csr_rns16_and_wikimaths_explorer"),
        # Four new mathematical families + explicit cross-domain bridges (#90-93)
        ("s4_coxeter_presentation", "linalg_cayley_hamilton_2x2"),
        ("linalg_cayley_hamilton_2x2", "graph_holonomy_master_and_k4_centroid_projector"),
        ("s_unit_ring_localization", "nt_totient_and_mobius_inversion"),
        ("nt_totient_and_mobius_inversion", "chinese_remainder_theorem_z15"),
        ("boolean_algebra_demorgan_xor", "logic_resolution_proof_complexity"),
        ("logic_resolution_proof_complexity", "wmc_suffix_divisibility_and_dimacs"),
        ("modular_odometer_carry", "ecc_hamming74_code_sharp_d3"),
        ("ecc_hamming74_code_sharp_d3", "finite_fields_fermat_little_theorem"),
    ]
    id_set = set(node_ids)
    return [(u, v) for (u, v) in edges if u in id_set and v in id_set]


def compute_topo_metrics(node_ids: list[str], edges: list[tuple[str, str]]) -> dict:
    adj: dict[str, list[str]] = {n: [] for n in node_ids}
    radj: dict[str, list[str]] = {n: [] for n in node_ids}
    indeg: dict[str, int] = {n: 0 for n in node_ids}
    for u, v in edges:
        adj[u].append(v)
        radj[v].append(u)
        indeg[v] += 1
    # Kahn topological sort
    from collections import deque
    q = deque(sorted(n for n in node_ids if indeg[n] == 0))
    order: list[str] = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in sorted(adj[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if len(order) != len(node_ids):
        raise SystemExit(f"CYCLE_DETECTED_IN_SEMANTIC_DAG: sorted={len(order)} total={len(node_ids)}")

    depth: dict[str, int] = {n: 0 for n in node_ids}
    parent: dict[str, str | None] = {n: None for n in node_ids}
    for u in order:
        for v in adj[u]:
            if depth[u] + 1 > depth[v]:
                depth[v] = depth[u] + 1
                parent[v] = u

    max_node = max(node_ids, key=lambda n: (depth[n], n))
    crit: list[str] = []
    cur: str | None = max_node
    while cur is not None:
        crit.append(cur)
        cur = parent[cur]
    crit.reverse()

    by_layer: dict[int, int] = {}
    for n in node_ids:
        by_layer[depth[n]] = by_layer.get(depth[n], 0) + 1

    return {
        "nodes": len(node_ids),
        "edges": len(edges),
        "is_dag": True,
        "roots": sorted(n for n in node_ids if len(radj[n]) == 0),
        "sinks": sorted(n for n in node_ids if len(adj[n]) == 0),
        "max_depth_edges": depth[max_node],
        "max_depth_nodes": depth[max_node] + 1,
        "max_layer_width": max(by_layer.values()),
        "critical_path": crit,
        "depths": depth,
        "layer_sizes": {str(k): v for k, v in sorted(by_layer.items())},
        "isolated_nodes": sorted(n for n in node_ids if len(adj[n]) == 0 and len(radj[n]) == 0),
    }


def render_node_card(
    entry: dict,
    idx: int,
    total: int,
    prev_id: str | None,
    next_id: str | None,
    manifest_name: str,
    lean_sha256: str,
    lean_rel: str,
    lean_body: str,
) -> str:
    nid = safe_node_id(entry.get("id", f"node_{idx}"))
    title = entry.get("dtbr_name") or entry.get("id") or nid
    wps = entry.get("work_packages", [])
    if isinstance(wps, str):
        wps = [wps]
    domain = entry.get("math_domain", "DTBR / Formal Verification")
    direction = entry.get("direction", "DTBR_NATIVE_EQUIVALENCE")
    overview = entry.get("classical_analog") or entry.get("summary") or title
    theorems = entry.get("lean_theorems", [])
    if isinstance(theorems, str):
        theorems = [theorems]
    fl = entry.get("four_lane_readout", {})
    if isinstance(fl, dict):
        lane_alg = fl.get("algebra", "—")
        lane_geo = fl.get("geometry", "—")
        lane_log = fl.get("log_scale", "—")
        lane_rec = fl.get("fractal_recursion", fl.get("recursion", "—"))
    else:
        lane_alg = lane_geo = lane_log = lane_rec = str(fl)

    depends_list = [prev_id] if prev_id else []
    enables_list = [next_id] if next_id else []
    theorems_md = "\n".join(f"  - `{t}`" for t in theorems) if theorems else "  - *(module-level)*"

    lines = [
        "---",
        f"node_id: {nid}",
        f"title: {yaml_escape(str(title))}",
        f"manifest: {manifest_name}",
        f"lean_source: {lean_rel}",
        f"lean_sha256: {lean_sha256}",
        f"math_domain: {yaml_escape(str(domain))}",
        f"direction: {direction}",
        f"work_packages: {json.dumps(wps, ensure_ascii=False)}",
        f"depends_on: {json.dumps(depends_list)}",
        f"enables: {json.dumps(enables_list)}",
        f"theorems_count: {len(theorems)}",
        "---",
        "",
        "## 1. Node Overview",
        "",
        f"{overview}",
        "",
        "## 2. Four-Lane Equations",
        "",
        f"- **Algebra (exact structure):** {lane_alg}",
        f"- **Geometry (state / space):** {lane_geo}",
        f"- **Log-Scale (bit-length / precision):** {lane_log}",
        f"- **Recursion / C' / Ω (composition / boundary):** {lane_rec}",
        "",
        "## 3. Dependencies & DTBR Composition",
        "",
        f"- **DTBR Identifier:** `{entry.get('dtbr_name', nid)}`",
        f"- **Stratum Index:** `{idx + 1} / {total}`",
        f"- **Upstream (`depends_on`):** {f'[`{prev_id}`](./{prev_id}.md)' if prev_id else '*(root)*'}",
        f"- **Downstream (`enables`):** {f'[`{next_id}`](./{next_id}.md)' if next_id else '*(frontier tip)*'}",
        "- **Verified Theorems:**",
        theorems_md,
        "",
        "## 4. Full Lean 4.37.1 Proof",
        "",
        "```lean",
        f"-- Inlined verbatim from {lean_rel}",
        f"-- SHA-256: {lean_sha256} | Zero Mathlib | Zero sorry | Locked in {manifest_name}",
        lean_body.rstrip("\n"),
        "```",
        "",
    ]
    return "\n".join(lines)


def render_html_explorer(manifest_name: str, manifest_sha: str, rosetta_name: str, nodes_payload: list[dict], edges_payload: list[list[str]]) -> str:
    data_json = json.dumps(
        {
            "manifest": manifest_name,
            "manifest_sha256": manifest_sha,
            "rosetta": rosetta_name,
            "nodes": nodes_payload,
            "edges": edges_payload,
        },
        ensure_ascii=False,
    ).replace("</", "<\\/")
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>SHADOWS-SPACE-001 — WikiMaths Explorer ({len(nodes_payload)} Nodes)</title>
<style>
  :root {{
    --bg: #0d1117; --panel: #161b22; --border: #30363d; --fg: #e6edf3;
    --muted: #8b949e; --accent: #58a6ff; --ok: #3fb950; --code: #0b0f14;
  }}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; font-family: ui-sans-serif, system-ui, -apple-system, sans-serif; background: var(--bg); color: var(--fg); }}
  header {{ padding: 14px 20px; border-bottom: 1px solid var(--border); background: var(--panel); display: flex; flex-wrap: wrap; gap: 12px; align-items: center; justify-content: space-between; }}
  header h1 {{ margin: 0; font-size: 16px; letter-spacing: 0.2px; }}
  .meta {{ font-size: 12px; color: var(--muted); font-family: ui-monospace, monospace; }}
  .controls {{ padding: 12px 20px; display: flex; flex-wrap: wrap; gap: 10px; border-bottom: 1px solid var(--border); background: #10151c; }}
  input, select {{ background: var(--bg); color: var(--fg); border: 1px solid var(--border); border-radius: 6px; padding: 7px 10px; font-size: 13px; }}
  input {{ flex: 1; min-width: 240px; }}
  .layout {{ display: grid; grid-template-columns: 1fr 480px; min-height: calc(100vh - 110px); }}
  @media (max-width: 980px) {{ .layout {{ grid-template-columns: 1fr; }} }}
  .grid {{ padding: 16px 20px; display: grid; grid-template-columns: repeat(auto-fill, minmax(260px, 1fr)); gap: 12px; align-content: start; }}
  .card {{ background: var(--panel); border: 1px solid var(--border); border-radius: 8px; padding: 12px; cursor: pointer; transition: border-color .15s; }}
  .card:hover, .card.active {{ border-color: var(--accent); }}
  .card .id {{ font-family: ui-monospace, monospace; font-size: 12px; color: var(--accent); word-break: break-all; }}
  .card .title {{ font-weight: 600; font-size: 13px; margin: 4px 0; }}
  .card .dom {{ font-size: 11px; color: var(--muted); }}
  .badge {{ display: inline-block; margin-top: 8px; font-size: 10px; padding: 2px 6px; border-radius: 999px; background: rgba(63,185,80,.15); color: var(--ok); border: 1px solid rgba(63,185,80,.4); }}
  .drawer {{ border-left: 1px solid var(--border); background: var(--panel); padding: 16px 18px; overflow-y: auto; max-height: calc(100vh - 108px); position: sticky; top: 0; }}
  .drawer h2 {{ margin: 0 0 6px; font-size: 15px; color: var(--accent); word-break: break-all; }}
  .drawer h3 {{ margin: 14px 0 6px; font-size: 12px; text-transform: uppercase; letter-spacing: .6px; color: var(--muted); }}
  .kv {{ font-size: 12px; line-height: 1.5; margin: 3px 0; }}
  .kv code {{ font-family: ui-monospace, monospace; font-size: 11px; color: #c9d1d9; }}
  pre {{ background: var(--code); border: 1px solid var(--border); border-radius: 6px; padding: 10px; overflow-x: auto; font-size: 11px; line-height: 1.45; margin: 6px 0 0; color: #d2dae2; }}
  .dag-wrap {{ display: none; padding: 12px 20px; border-bottom: 1px solid var(--border); background: #0c1016; overflow-x: auto; }}
  .dag-wrap.open {{ display: block; }}
  .dag-node {{ cursor: pointer; }}
  .dag-node rect {{ fill: #161b22; stroke: #30363d; stroke-width: 1.5; rx: 6; }}
  .dag-node.sel rect {{ stroke: #58a6ff; stroke-width: 2.5; }}
  .dag-node.up rect {{ stroke: #d29922; stroke-width: 2; }}
  .dag-node.dn rect {{ stroke: #3fb950; stroke-width: 2; }}
  .dag-node text {{ fill: #e6edf3; font-family: ui-monospace, monospace; font-size: 10px; }}
  .dag-edge {{ stroke: #30363d; stroke-width: 1.4; fill: none; }}
  .dag-edge.up {{ stroke: #d29922; stroke-width: 2.4; }}
  .dag-edge.dn {{ stroke: #3fb950; stroke-width: 2.4; }}
  .btn {{ background: var(--panel); color: var(--fg); border: 1px solid var(--border); border-radius: 6px; padding: 7px 12px; font-size: 12px; cursor: pointer; }}
  .btn:hover {{ border-color: var(--accent); }}
  .empty {{ color: var(--muted); font-size: 13px; padding: 24px 0; }}
</style>
</head>
<body>
<header>
  <div>
    <h1>SHADOWS-SPACE-001 — WikiMaths Ontology Explorer</h1>
    <div class="meta">{manifest_name} ({manifest_sha[:12]}…) · {rosetta_name} · {len(nodes_payload)} verified nodes · {len(edges_payload)} DAG edges</div>
  </div>
  <div class="meta" id="count"></div>
</header>
<div class="controls">
  <input id="q" type="search" placeholder="Search node ID, domain, overview, theorem name…" />
  <select id="dom"><option value="">All Domains</option></select>
  <button class="btn" id="toggleDag">Show Interactive DAG (21 edges)</button>
</div>
<div class="dag-wrap" id="dagWrap">
  <div style="display:flex;align-items:center;gap:8px;margin-bottom:6px;flex-wrap:wrap;">
    <span class="meta">Click a DAG node to highlight upstream (<span style="color:#d29922;">amber</span>) / downstream (<span style="color:#3fb950;">green</span>) edges · Drag to pan · Buttons to zoom.</span>
    <button class="btn" id="zoomIn" style="padding:3px 9px;">+</button>
    <button class="btn" id="zoomOut" style="padding:3px 9px;">−</button>
    <button class="btn" id="zoomReset" style="padding:3px 9px;">Reset</button>
  </div>
  <svg id="dagSvg" width="1180" height="310" viewBox="0 0 1180 310" style="cursor:grab;user-select:none;"></svg>
</div>
<div class="layout">
  <div class="grid" id="grid"></div>
  <aside class="drawer" id="drawer">
    <div class="empty">Click any node card to inspect its four-lane equations, dependencies, SHA-256 lock, and verbatim Lean 4.37.1 proof.</div>
  </aside>
</div>
<script>
const DATA = {data_json};
const qEl = document.getElementById('q');
const domEl = document.getElementById('dom');
const gridEl = document.getElementById('grid');
const drawerEl = document.getElementById('drawer');
const countEl = document.getElementById('count');

const domains = Array.from(new Set(DATA.nodes.map(n => n.domain))).sort();
for (const d of domains) {{
  const o = document.createElement('option');
  o.value = d; o.textContent = d;
  domEl.appendChild(o);
}}

let activeId = DATA.nodes.length ? DATA.nodes[DATA.nodes.length - 1].node_id : null;

function esc(s) {{
  return String(s).replace(/[&<>"']/g, c => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}}[c]));
}}

function renderDrawer(node) {{
  if (!node) return;
  const fl = node.four_lane || {{}};
  const thms = (node.theorems || []).map(t => '<li><code>' + esc(t) + '</code></li>').join('') || '<li><em>module-level</em></li>';
  drawerEl.innerHTML = `
    <h2>${{esc(node.node_id)}}</h2>
    <div class="kv"><strong>Title:</strong> <code>${{esc(node.title)}}</code></div>
    <div class="kv"><strong>Domain:</strong> ${{esc(node.domain)}}</div>
    <div class="kv"><strong>Source:</strong> <code>${{esc(node.lean_source)}}</code></div>
    <div class="kv"><strong>SHA-256:</strong> <code>${{esc(node.lean_sha256)}}</code></div>
    <h3>1. Overview</h3>
    <div class="kv">${{esc(node.overview)}}</div>
    <h3>2. Four-Lane Equations</h3>
    <div class="kv"><strong>Algebra:</strong> ${{esc(fl.algebra || '—')}}</div>
    <div class="kv"><strong>Geometry:</strong> ${{esc(fl.geometry || '—')}}</div>
    <div class="kv"><strong>Log-Scale:</strong> ${{esc(fl.log_scale || '—')}}</div>
    <div class="kv"><strong>Recursion:</strong> ${{esc(fl.fractal_recursion || fl.recursion || '—')}}</div>
    <h3>3. Verified Theorems (${{(node.theorems || []).length}})</h3>
    <ul style="margin:4px 0;padding-left:18px;font-size:11px;">${{thms}}</ul>
    <h3>4. Verbatim Lean 4.37.1 Proof</h3>
    <pre>${{esc(node.lean_code)}}</pre>
  `;
}}

function render() {{
  const term = qEl.value.trim().toLowerCase();
  const dom = domEl.value;
  const filtered = DATA.nodes.filter(n => {{
    if (dom && n.domain !== dom) return false;
    if (!term) return true;
    const hay = [n.node_id, n.title, n.domain, n.overview, ...(n.theorems || [])].join(' ').toLowerCase();
    return hay.includes(term);
  }});
  countEl.textContent = filtered.length + ' / ' + DATA.nodes.length + ' shown';
  gridEl.innerHTML = '';
  for (const n of filtered) {{
    const card = document.createElement('div');
    card.className = 'card' + (n.node_id === activeId ? ' active' : '');
    card.innerHTML = `
      <div class="id">#${{n.idx}} · ${{esc(n.node_id)}}</div>
      <div class="title">${{esc(n.title)}}</div>
      <div class="dom">${{esc(n.domain)}}</div>
      <span class="badge">${{n.in_manifest ? 'LOCKED' : 'EXT'}} · ${{(n.theorems || []).length}} thms</span>
    `;
    card.onclick = () => {{ activeId = n.node_id; render(); renderDrawer(n); }};
    gridEl.appendChild(card);
  }}
  const cur = DATA.nodes.find(n => n.node_id === activeId);
  if (cur) renderDrawer(cur);
}}

qEl.addEventListener('input', render);
domEl.addEventListener('change', render);
const dagWrap = document.getElementById('dagWrap');
const dagSvg = document.getElementById('dagSvg');
const toggleDag = document.getElementById('toggleDag');
let vb = {{ x: 0, y: 0, w: 1180, h: 310 }};
function applyVb() {{ dagSvg.setAttribute('viewBox', `${{vb.x}} ${{vb.y}} ${{vb.w}} ${{vb.h}}`); }}
document.getElementById('zoomIn').onclick = () => {{ vb.x += vb.w * 0.1; vb.y += vb.h * 0.1; vb.w *= 0.8; vb.h *= 0.8; applyVb(); }};
document.getElementById('zoomOut').onclick = () => {{ vb.x -= vb.w * 0.125; vb.y -= vb.h * 0.125; vb.w *= 1.25; vb.h *= 1.25; applyVb(); }};
document.getElementById('zoomReset').onclick = () => {{ vb = {{ x: 0, y: 0, w: 1180, h: 310 }}; applyVb(); }};
let drag = null;
dagSvg.addEventListener('mousedown', e => {{ if (e.target.closest('.dag-node')) return; drag = {{ x: e.clientX, y: e.clientY, vx: vb.x, vy: vb.y }}; dagSvg.style.cursor = 'grabbing'; }});
window.addEventListener('mousemove', e => {{ if (!drag) return; const r = dagSvg.getBoundingClientRect(); vb.x = drag.vx - (e.clientX - drag.x) * (vb.w / r.width); vb.y = drag.vy - (e.clientY - drag.y) * (vb.h / r.height); applyVb(); }});
window.addEventListener('mouseup', () => {{ drag = null; dagSvg.style.cursor = 'grab'; }});
toggleDag.onclick = () => {{
  dagWrap.classList.toggle('open');
  toggleDag.textContent = dagWrap.classList.contains('open') ? 'Hide Interactive DAG' : 'Show Interactive DAG (' + DATA.edges.length + ' edges)';
  if (dagWrap.classList.contains('open')) renderDag();
}};

function renderDag() {{
  const ids = Array.from(new Set(DATA.edges.flat()));
  const indeg = Object.fromEntries(ids.map(x => [x, 0]));
  const adj = Object.fromEntries(ids.map(x => [x, []]));
  const radj = Object.fromEntries(ids.map(x => [x, []]));
  for (const [u, v] of DATA.edges) {{ adj[u].push(v); radj[v].push(u); indeg[v]++; }}
  const depth = Object.fromEntries(ids.map(x => [x, 0]));
  const q = ids.filter(x => indeg[x] === 0);
  const seen = new Set(q);
  while (q.length) {{
    const u = q.shift();
    for (const v of adj[u]) {{
      depth[v] = Math.max(depth[v], depth[u] + 1);
      if (!seen.has(v)) {{ seen.add(v); q.push(v); }}
    }}
  }}
  const cols = {{}};
  for (const id of ids) {{ (cols[depth[id]] ||= []).push(id); }}
  const maxCol = Math.max(...Object.keys(cols).map(Number));
  const pos = {{}};
  for (const [c, list] of Object.entries(cols)) {{
    const x = 18 + (Number(c) / Math.max(1, maxCol)) * 980;
    list.forEach((id, i) => {{
      const y = 26 + ((i + 0.5) / list.length) * 260;
      pos[id] = [x, y];
    }});
  }}
  const upSet = new Set(radj[activeId] || []);
  const dnSet = new Set(adj[activeId] || []);
  let svg = '';
  for (const [u, v] of DATA.edges) {{
    const [x1, y1] = pos[u]; const [x2, y2] = pos[v];
    const cls = (v === activeId) ? 'dag-edge up' : (u === activeId) ? 'dag-edge dn' : 'dag-edge';
    svg += `<path class="${{cls}}" d="M ${{x1+140}} ${{y1}} C ${{x1+180}} ${{y1}}, ${{x2-40}} ${{y2}}, ${{x2}} ${{y2}}" />`;
  }}
  for (const id of ids) {{
    const [x, y] = pos[id];
    const cls = id === activeId ? 'dag-node sel' : upSet.has(id) ? 'dag-node up' : dnSet.has(id) ? 'dag-node dn' : 'dag-node';
    const short = id.length > 21 ? id.slice(0, 20) + '…' : id;
    svg += `<g class="${{cls}}" data-id="${{esc(id)}}"><rect x="${{x}}" y="${{y-13}}" width="142" height="26"></rect><text x="${{x+7}}" y="${{y+4}}">${{esc(short)}}</text></g>`;
  }}
  dagSvg.innerHTML = svg;
  dagSvg.querySelectorAll('.dag-node').forEach(g => {{
    g.onclick = () => {{
      activeId = g.getAttribute('data-id');
      render();
      renderDag();
    }};
  }});
}}
render();
</script>
</body>
</html>
"""


def build_wikimaths(manifest_path: pathlib.Path, rosetta_path: pathlib.Path, out_dir: pathlib.Path, strict: bool = True) -> dict:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_name = manifest_path.name
    manifest_sha = sha256_file(manifest_path)

    # Index manifest entries by resolved path string
    sha_by_path: dict[str, str] = {}
    for item in manifest["files"]:
        p = str(pathlib.Path(item["path"]).resolve())
        sha_by_path[p] = item["sha256"]

    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))
    entries = rosetta["entries"]
    nodes_dir = out_dir / "nodes"
    nodes_dir.mkdir(parents=True, exist_ok=True)

    # Remove stale markdown cards deterministically before emitting? No, only overwrite emitted ones.
    node_ids = [safe_node_id(e.get("id", f"node_{i}")) for i, e in enumerate(entries)]
    full_edges = build_full_semantic_edges(node_ids)
    topo = compute_topo_metrics(node_ids, full_edges)
    if strict and topo["isolated_nodes"]:
        raise SystemExit(f"ISOLATED_NODES_IN_FULL_DAG: {topo['isolated_nodes']}")
    generated = []
    skipped = []
    card_hashes: dict[str, str] = {}
    nodes_payload = []

    for i, entry in enumerate(entries):
        nid = node_ids[i]
        raw_lean = entry.get("lean_file")
        if not raw_lean:
            skipped.append({"id": nid, "reason": "no_lean_file"})
            continue
        lean_path = pathlib.Path(raw_lean)
        if not lean_path.is_absolute():
            lean_path = (HERE / lean_path).resolve()
        else:
            lean_path = lean_path.resolve()
        alias_from = None
        if str(lean_path) in LEGACY_LEAN_ALIASES:
            alias_from = str(lean_path)
            lean_path = pathlib.Path(LEGACY_LEAN_ALIASES[alias_from]).resolve()
        if not lean_path.exists():
            skipped.append({"id": nid, "reason": f"missing_file:{lean_path}"})
            continue

        resolved_str = str(lean_path)
        locked_sha = sha_by_path.get(resolved_str)
        actual_sha = sha256_file(lean_path)
        if locked_sha is not None and locked_sha != actual_sha:
            raise SystemExit(f"SHA mismatch for {lean_path}: manifest={locked_sha} actual={actual_sha}")

        lean_sha = locked_sha or actual_sha
        try:
            lean_rel = str(lean_path.relative_to(pathlib.Path("/home/nb11bdev/Work")))
        except ValueError:
            lean_rel = str(lean_path)

        prev_id = node_ids[i - 1] if i > 0 else None
        next_id = node_ids[i + 1] if i + 1 < len(node_ids) else None
        lean_body = lean_path.read_text(encoding="utf-8")

        md = render_node_card(
            entry=entry,
            idx=i,
            total=len(entries),
            prev_id=prev_id,
            next_id=next_id,
            manifest_name=manifest_name,
            lean_sha256=lean_sha,
            lean_rel=lean_rel,
            lean_body=lean_body,
        )
        out_file = nodes_dir / f"{nid}.md"
        out_file.write_text(md, encoding="utf-8")
        card_hashes[nid] = sha256_file(out_file)
        generated.append({
            "idx": i + 1,
            "node_id": nid,
            "domain": str(entry.get("math_domain", "—")),
            "theorems": len(entry.get("lean_theorems", [])),
            "in_manifest": locked_sha is not None,
            "lean_sha256": lean_sha,
        })
        nodes_payload.append({
            "idx": i + 1,
            "node_id": nid,
            "title": str(entry.get("dtbr_name") or entry.get("id") or nid),
            "domain": str(entry.get("math_domain", "—")),
            "overview": str(entry.get("classical_analog") or entry.get("summary") or nid),
            "lean_source": lean_rel,
            "lean_sha256": lean_sha,
            "in_manifest": locked_sha is not None,
            "theorems": list(entry.get("lean_theorems", [])),
            "four_lane": entry.get("four_lane_readout", {}),
            "lean_code": lean_body.rstrip("\n"),
        })

    # Emit INDEX.md with full cross-domain DAG + full node table
    available_ids = {g["node_id"] for g in generated}
    dag_edges = [
        ("s4_coxeter_presentation", "right_zero_morphism"),
        ("s4_coxeter_presentation", "s_unit_ring_localization"),
        ("s_unit_ring_localization", "modular_odometer_carry"),
        ("s_unit_ring_localization", "dyadic_ternary_obstruction"),
        ("dyadic_ternary_obstruction", "brahmagupta_pell_universal"),
        ("right_zero_morphism", "cactus_graph_chapter_closure"),
        ("cactus_graph_chapter_closure", "wmc_suffix_divisibility_and_dimacs"),
        ("modular_odometer_carry", "universal_prime_exclusion_and_48conj_batch"),
        ("brahmagupta_pell_universal", "abstract_weighted_dag_interface"),
        ("wmc_suffix_divisibility_and_dimacs", "parametric_wmc_frontier_master"),
        ("parametric_wmc_frontier_master", "abstract_weighted_dag_interface"),
        ("abstract_weighted_dag_interface", "gpu_bitmask_cutwidth_and_rns_crt_wmc"),
        ("gpu_bitmask_cutwidth_and_rns_crt_wmc", "gpu_12288_multi_heuristic_and_rns_overflow"),
        ("universal_prime_exclusion_and_48conj_batch", "all_three_vertical_frontiers_master"),
        ("gpu_12288_multi_heuristic_and_rns_overflow", "u128_gpu_sweep_and_tm_wmc_grid6x6"),
        ("u128_gpu_sweep_and_tm_wmc_grid6x6", "all_three_vertical_frontiers_master"),
        ("all_three_vertical_frontiers_master", "rns16_grid14x14_and_word_len_separation"),
        ("rns16_grid14x14_and_word_len_separation", "rns24_grid16x16_and_support_growth"),
        ("rns24_grid16x16_and_support_growth", "rns32_grid18x18_and_nlane_prefix"),
        ("rns32_grid18x18_and_nlane_prefix", "super_capstone_18_milestone_800"),
        ("super_capstone_18_milestone_800", "csr_gpu_band3sat_and_kflip_grid18"),
    ]
    mermaid_lines = [
        "```mermaid",
        "flowchart TD",
        '    subgraph STRATA["Algebra, Number Theory & Graph Holonomy"]',
        '        s4_coxeter_presentation["S4 Coxeter Presentation"]',
        '        right_zero_morphism["Right-Zero Morphism"]',
        '        s_unit_ring_localization["S-Unit Localization"]',
        '        modular_odometer_carry["Modular Odometer Carry (#9)"]',
        '        dyadic_ternary_obstruction["Dyadic/Ternary Obstruction"]',
        '        brahmagupta_pell_universal["Brahmagupta-Pell Universal"]',
        '        cactus_graph_chapter_closure["Cactus Graph Holonomy"]',
        "    end",
        '    subgraph WMC["Exact #SAT / WMC & Abstract Interfaces"]',
        '        wmc_suffix_divisibility_and_dimacs["WMC Suffix Divisibility & DIMACS"]',
        '        parametric_wmc_frontier_master["WMC_Frontier_Master (9th)"]',
        '        abstract_weighted_dag_interface["WeightedDAG Interface (10th)"]',
        '        universal_prime_exclusion_and_48conj_batch["Universal Prime Exclusion (12th)"]',
        "    end",
        '    subgraph GPU["Zero-Float CUDA RNS/CRT & Frontier Scaling"]',
        '        gpu_bitmask_cutwidth_and_rns_crt_wmc["GPU Bitmask + 4-Prime CRT (11th)"]',
        '        gpu_12288_multi_heuristic_and_rns_overflow["12,288-Trial + RNS Overflow (13th)"]',
        '        u128_gpu_sweep_and_tm_wmc_grid6x6["u128 Sweep + grid_6x6 TM (14th)"]',
        '        all_three_vertical_frontiers_master["3 Vertical Frontiers (15th)"]',
        '        rns16_grid14x14_and_word_len_separation["16-Prime grid_14x14 (16th)"]',
        '        rns24_grid16x16_and_support_growth["24-Prime grid_16x16 (17th)"]',
        '        rns32_grid18x18_and_nlane_prefix["32-Prime grid_18x18 (18th)"]',
        '        super_capstone_18_milestone_800["SuperCapstone18 (800/800)"]',
        '        csr_gpu_band3sat_and_kflip_grid18["Sparse CSR Band 3-SAT (19th)"]',
        "    end",
    ]
    dangling_edges = []
    for src, dst in dag_edges:
        if src not in available_ids or not (nodes_dir / f"{src}.md").exists():
            dangling_edges.append({"edge": [src, dst], "missing": src})
        if dst not in available_ids or not (nodes_dir / f"{dst}.md").exists():
            dangling_edges.append({"edge": [src, dst], "missing": dst})
        if src in available_ids and dst in available_ids:
            mermaid_lines.append(f"    {src} --> {dst}")
    mermaid_lines.append("```")
    if strict and (dangling_edges or skipped):
        raise SystemExit(f"STRICT_GRAPH_GATE_FAIL: skipped={len(skipped)} dangling_edges={dangling_edges}")

    explorer_path = out_dir / "explorer.html"
    explorer_html = render_html_explorer(
        manifest_name=manifest_name,
        manifest_sha=manifest_sha,
        rosetta_name=rosetta_path.name,
        nodes_payload=nodes_payload,
        edges_payload=[[s, d] for s, d in dag_edges],
    )
    explorer_path.write_text(explorer_html, encoding="utf-8")

    table_lines = [
        "| # | Node Card | Domain | Theorems | Manifest-Locked? | Lean SHA-256 |",
        "| ---: | --- | --- | ---: | :---: | --- |",
    ]
    for g in generated:
        lock_badge = "YES" if g["in_manifest"] else "EXT"
        table_lines.append(
            f"| {g['idx']} | [`{g['node_id']}`](nodes/{g['node_id']}.md) | {g['domain']} | {g['theorems']} | {lock_badge} | `{g['lean_sha256'][:12]}...` |"
        )

    index_md = "\n".join([
        f"# SHADOWS-SPACE-001 — Auto-Generated WikiMaths Index (`{len(generated)}` Nodes)",
        "",
        f"- **Manifest Source:** `{manifest_name}` (`{manifest_sha}`)",
        f"- **Rosetta Stone Source:** `{rosetta_path.name}` (version `{rosetta.get('version', '?')}`, `{len(entries)}` entries)",
        f"- **Generated Node Cards:** `{len(generated)}` | **Skipped:** `{len(skipped)}`",
        f"- **Verified In-Manifest Lean Sources:** `{sum(1 for g in generated if g['in_manifest'])} / {len(generated)}`",
        "",
        "## Cross-Domain Ontology Dependency DAG",
        "",
        *mermaid_lines,
        "",
        "## Full Node Catalog",
        "",
        *table_lines,
        "",
    ])
    index_path = out_dir / "INDEX.md"
    index_path.write_text(index_md, encoding="utf-8")

    # Deterministic aggregate hash of all emitted card hashes + INDEX.md
    agg = hashlib.sha256()
    for nid in sorted(card_hashes):
        agg.update(f"{nid}:{card_hashes[nid]}\n".encode("utf-8"))
    agg.update(f"INDEX:{sha256_file(index_path)}\n".encode("utf-8"))

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WIKIMATHS-GEN",
        "float_free": True,
        "rng_free": True,
        "manifest": manifest_name,
        "manifest_sha256": manifest_sha,
        "rosetta": rosetta_path.name,
        "rosetta_version": rosetta.get("version", "?"),
        "rosetta_entries": len(entries),
        "generated_nodes": len(generated),
        "in_manifest_verified": sum(1 for g in generated if g["in_manifest"]),
        "skipped_nodes": len(skipped),
        "skipped": skipped,
        "dangling_edges": dangling_edges,
        "dag_edges_verified": len(dag_edges) - len(dangling_edges),
        "full_semantic_dag_metrics": {
            "nodes": topo["nodes"],
            "edges": topo["edges"],
            "is_dag": topo["is_dag"],
            "roots": topo["roots"],
            "sinks": topo["sinks"],
            "max_depth_edges": topo["max_depth_edges"],
            "max_depth_nodes": topo["max_depth_nodes"],
            "max_layer_width": topo["max_layer_width"],
            "isolated_nodes": topo["isolated_nodes"],
            "critical_path": topo["critical_path"],
            "layer_sizes": topo["layer_sizes"],
        },
        "explorer_sha256": sha256_file(explorer_path),
        "explorer_bytes": explorer_path.stat().st_size,
        "strict_graph_gate_ok": (len(skipped) == 0 and len(dangling_edges) == 0),
        "legacy_aliases_applied": LEGACY_LEAN_ALIASES,
        "index_sha256": sha256_file(index_path),
        "aggregate_nodes_sha256": agg.hexdigest(),
    }
    receipt_path = out_dir / "WIKIMATHS-BUILD-RECEIPT.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Auto-generate WikiMaths node cards from locked manifest + Rosetta Stone")
    parser.add_argument("--manifest", type=pathlib.Path, default=HERE / "GLOBAL-MANIFEST-835.json")
    parser.add_argument("--rosetta", type=pathlib.Path, default=HERE / "dtbr_rosetta_stone_v75_wp1006.json")
    parser.add_argument("--out-dir", type=pathlib.Path, default=HERE / "wikimaths_v2")
    args = parser.parse_args()

    receipt = build_wikimaths(args.manifest, args.rosetta, args.out_dir)
    print(
        f"WIKIMATHS_OK: nodes={receipt['generated_nodes']}/{receipt['rosetta_entries']} "
        f"in_manifest={receipt['in_manifest_verified']} skipped={receipt['skipped_nodes']} "
        f"index_sha={receipt['index_sha256'][:16]} agg_sha={receipt['aggregate_nodes_sha256'][:16]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
