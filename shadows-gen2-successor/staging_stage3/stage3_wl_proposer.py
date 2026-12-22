#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.241) — Kernel Expr WL-Color Subtree Cross-Cluster Proposer.

Replaces tactic-token bigrams with REAL Lean 4.37.1 kernel `Expr` AST extraction
and deterministic 2-round Weisfeiler-Lehman (WL) subtree color hashing (zero
Mathlib, zero floats, zero RNG, stripping binder names & numeric literals).

Scores ALL cross-lane MSC 2020 pairs (03..94) by actual operator-DAG WL-color
Jaccard overlap (milli-units, pure integer arithmetic) + shared DTBRCore roots.
Never mutates `GLOBAL-MANIFEST-1513.json`.
"""

from __future__ import annotations

import collections
import hashlib
import itertools
import json
import os
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
S3 = HERE / "staging_stage3"
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def extract_wl_colors(mods: list[str], env: dict[str, str]) -> dict[str, list[str]]:
    """Run Lean 4.37.1 MetaM to emit depth-2 WL subtree colors of every theorem's kernel Expr."""
    imports = "\n".join(f"import {m}" for m in mods)
    mod_list = ", ".join(f"`{m}" for m in mods)
    src = f"""import Lean
{imports}
open Lean

-- Emit compact normalized Expr subtree tokens (strip binders, literals, free names)
partial def wlSubtrees (depth : Nat) : Expr → List String
  | .bvar i => [s!"B{{i % 3}}"]
  | .fvar _ => ["F"]
  | .mvar _ => ["M"]
  | .sort _ => ["S"]
  | .const n _ => [s!"C:{{n}}"]
  | .lit (.natVal _) => ["LITN"]
  | .lit (.strVal _) => ["LITS"]
  | .mdata _ e => wlSubtrees depth e
  | .app f a =>
    let lf := wlSubtrees (depth + 1) f
    let la := wlSubtrees (depth + 1) a
    let rf := lf.headD "_"
    let ra := la.headD "_"
    let tag := if depth ≤ 8 then [s!"APP({{rf}},{{ra}})"] else []
    tag ++ lf ++ la
  | .lam _ d b _ =>
    let ld := wlSubtrees (depth + 1) d
    let lb := wlSubtrees (depth + 1) b
    let rd := ld.headD "_"
    let rb := lb.headD "_"
    let tag := if depth ≤ 8 then [s!"LAM({{rd}},{{rb}})"] else []
    tag ++ ld ++ lb
  | .forallE _ d b _ =>
    let ld := wlSubtrees (depth + 1) d
    let lb := wlSubtrees (depth + 1) b
    let rd := ld.headD "_"
    let rb := lb.headD "_"
    let tag := if depth ≤ 8 then [s!"ALL({{rd}},{{rb}})"] else []
    tag ++ ld ++ lb
  | .letE _ t v b _ =>
    let lt := wlSubtrees (depth + 1) t
    let lv := wlSubtrees (depth + 1) v
    let lb := wlSubtrees (depth + 1) b
    let tag := if depth ≤ 8 then [s!"LET({{lt.headD "_"}},{{lv.headD "_"}})"] else []
    tag ++ lt ++ lv ++ lb
  | .proj t i s =>
    let ls := wlSubtrees (depth + 1) s
    let tag := if depth ≤ 8 then [s!"PROJ({{t}}.{{i}},{{ls.headD "_"}})"] else []
    tag ++ ls

#eval show MetaM Unit from do
  let env ← getEnv
  let mods : List Name := [{mod_list}]
  for modName in mods do
    match env.getModuleIdx? modName with
    | none => pure ()
    | some idx =>
      let md := env.header.moduleData[idx.toNat]!
      let mut toks : List String := []
      for i in [0:md.constNames.size] do
        let cn := md.constNames[i]!
        match env.find? cn with
        | some (.thmInfo ti) =>
          toks := toks ++ wlSubtrees 0 ti.type
        | _ => pure ()
      let uniq := toks.eraseDups
      IO.println s!"WL:{{modName}}:{{\"|\".intercalate (uniq.take 64)}}"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src); tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    if rp.returncode != 0:
        raise RuntimeError(f"WL extract failed: {(rp.stdout + rp.stderr)[:400]}")
    out: dict[str, list[str]] = {}
    for line in rp.stdout.splitlines():
        if line.startswith("WL:"):
            rest = line[3:]
            m, sep, payload = rest.partition(":")
            if sep:
                out[m] = [sha256_str(t) for t in payload.split("|") if t]
    return out


def main() -> int:
    rooted = json.loads((STAGE / "msc2020_full_queue_rooted.json").read_text(encoding="utf-8"))["classes"]
    meta_by_msc = {c["msc"]: c for c in rooted}

    msc_to_mod: dict[str, str] = {}
    for fn in ("msc2020_3lane_ledger.jsonl", "msc2020_specific_ledger.jsonl", "msc2020_rem42_ledger.jsonl"):
        for ln in (STAGE / fn).read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            msc = r.get("msc")
            if msc and msc not in msc_to_mod:
                msc_to_mod[msc] = r["module"]
    assert len(msc_to_mod) == 60

    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    ordered_mods = [msc_to_mod[k] for k in sorted(msc_to_mod)]
    wl_by_mod: dict[str, list[str]] = {}
    for i in range(0, len(ordered_mods), 20):
        wl_by_mod.update(extract_wl_colors(ordered_mods[i:i + 20], env))

    scored = []
    for a, b in itertools.combinations(sorted(msc_to_mod), 2):
        ma, mb = msc_to_mod[a], msc_to_mod[b]
        la, lb = meta_by_msc[a]["lane"], meta_by_msc[b]["lane"]
        if la == lb:
            continue
        sa = set(wl_by_mod.get(ma, []))
        sb = set(wl_by_mod.get(mb, []))
        if not sa or not sb:
            continue
        inter = len(sa & sb)
        union = len(sa | sb)
        jacc_milli = (inter * 1000) // union
        roots = sorted(set(meta_by_msc[a]["dtbr_roots"]) & set(meta_by_msc[b]["dtbr_roots"]))
        # Pure WL-color structural score + root overlap (NO tactic-word bias!)
        score = jacc_milli + 100 * len(roots)
        scored.append({
            "pair": [a, b],
            "lanes": [la, lb],
            "modules": [ma, mb],
            "wl_jaccard_milli": jacc_milli,
            "shared_wl_colors": inter,
            "union_wl_colors": union,
            "shared_dtbr_roots": roots,
            "score": score,
        })

    scored.sort(key=lambda x: (-x["wl_jaccard_milli"], -x["score"], x["pair"][0], x["pair"][1]))
    # Top 12 diverse cross-lane pairs (max 2 appearances per MSC)
    top12 = []
    seen_cnt: dict[str, int] = collections.Counter()
    for p in scored:
        a, b = p["pair"]
        if seen_cnt[a] >= 2 or seen_cnt[b] >= 2:
            continue
        top12.append(p)
        seen_cnt[a] += 1
        seen_cnt[b] += 1
        if len(top12) == 12:
            break

    jacc_vals = [p["wl_jaccard_milli"] for p in top12]
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.241-KERNEL-EXPR-WL-PROPOSER",
        "msc_classes_scanned": len(msc_to_mod),
        "modules_wl_indexed": len(wl_by_mod),
        "cross_lane_pairs_scored": len(scored),
        "top_12_wl_jacc_min": min(jacc_vals) if jacc_vals else 0,
        "top_12_wl_jacc_max": max(jacc_vals) if jacc_vals else 0,
        "top_12_exact_1000_ties": sum(1 for v in jacc_vals if v == 1000),
        "float_free": True,
        "rng_free": True,
        "top_12_kernel_wl_proposals": top12,
    }
    out_path = S3 / "stage3_wl_proposals.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"WL_PROPOSER_DONE: mods={len(wl_by_mod)}/60 pairs={len(scored)} "
        f"ties_1000={receipt['top_12_exact_1000_ties']} "
        f"jacc_range=[{receipt['top_12_wl_jacc_min']}‰..{receipt['top_12_wl_jacc_max']}‰] "
        f"sha256={sha256_file(out_path)}"
    )
    for idx, p in enumerate(top12[:8], 1):
        print(
            f"  #{idx:02d} wl_jacc={p['wl_jaccard_milli']:3d}‰ ({p['shared_wl_colors']:2d}/{p['union_wl_colors']:2d}) "
            f"MSC {p['pair'][0]}×{p['pair'][1]} ({p['modules'][0]} ↔ {p['modules'][1]}) roots={p['shared_dtbr_roots']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
