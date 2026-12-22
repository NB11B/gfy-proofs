#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.228) — Historical De Bruijn Backfill Audit.

Extracts canonical De Bruijn kernel Expr SHA-256 hashes directly from the
compiled historical `.olean` modules in `/tmp/dtbr_spine_olean` (zero Mathlib)
for `EQ-0001..EQ-5019` and checks:
  1. Internal cross-module alpha-equivalent duplicates inside historical corpus
  2. Any alpha-equivalent overlap between the 87 staged post-5K / RR theorems
     and the entire historical corpus.

Never mutates `GLOBAL-MANIFEST-1396.json` or any historical `.olean`.
"""

from __future__ import annotations

import collections
import hashlib
import json
import os
import pathlib
import subprocess
import tempfile

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = pathlib.Path("/tmp/dtbr_spine_olean")
BASE_DB = HERE / "equations_db_v22.jsonl"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def extract_module_dbj(mods: list[str], env: dict[str, str]) -> dict[str, str]:
    """Import a batch of historical modules and dump De Bruijn Expr SHA-256 for every theorem."""
    imports = "\n".join(f"import {m}" for m in mods)
    mod_list = ", ".join(f"`{m}" for m in mods)
    src = f"""import Lean
{imports}
open Lean

partial def dtbrExprToDbj : Expr → String
  | .bvar i => s!"(b {{i}})"
  | .fvar id => s!"(f {{id.name}})"
  | .mvar id => s!"(m {{id.name}})"
  | .sort u => s!"(sort {{u}})"
  | .const n us => s!"(c {{n}} {{us}})"
  | .app f a => s!"(app {{dtbrExprToDbj f}} {{dtbrExprToDbj a}})"
  | .lam _ d b _ => s!"(lam {{dtbrExprToDbj d}} {{dtbrExprToDbj b}})"
  | .forallE _ d b _ => s!"(all {{dtbrExprToDbj d}} {{dtbrExprToDbj b}})"
  | .letE _ t v b _ => s!"(let {{dtbrExprToDbj t}} {{dtbrExprToDbj v}} {{dtbrExprToDbj b}})"
  | .lit l => match l with
    | .natVal n => s!"(nat {{n}})"
    | .strVal s => s!"(str {{s}})"
  | .mdata _ e => dtbrExprToDbj e
  | .proj t i s => s!"(proj {{t}} {{i}} {{dtbrExprToDbj s}})"

#eval show MetaM Unit from do
  let env ← getEnv
  let targetMods : List Name := [{mod_list}]
  for modName in targetMods do
    match env.getModuleIdx? modName with
    | none => pure ()
    | some idx =>
      let modData := env.header.moduleData[idx.toNat]!
      for i in [0:modData.constNames.size] do
        let cname := modData.constNames[i]!
        match env.find? cname with
        | some (.thmInfo ti) =>
          IO.println s!"DBJ:{{cname}}:{{dtbrExprToDbj ti.type}}"
        | _ => pure ()
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(src)
        tp = pathlib.Path(tf.name)
    try:
        rp = subprocess.run([LEAN, str(tp)], env=env, capture_output=True, text=True, timeout=90)
    finally:
        tp.unlink(missing_ok=True)
    if rp.returncode != 0:
        raise RuntimeError(f"batch failed rc={rp.returncode}: {(rp.stdout + rp.stderr)[:400]}")
    out: dict[str, str] = {}
    for line in rp.stdout.splitlines():
        if line.startswith("DBJ:"):
            rest = line[4:]
            cname, sep, expr_s = rest.partition(":")
            if sep:
                out[cname] = sha256_str(expr_s)
    return out


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = str(OLEAN)

    # All compiled historical `.olean` modules (exclude staging Post5K_*, RR_*, Poison*)
    all_oleans = sorted(p.stem for p in OLEAN.glob("*.olean"))
    hist_mods = [
        m for m in all_oleans
        if not m.startswith(("Post5K_", "RR_", "MSC", "Poison", "Alpha", "Taint"))
    ]

    hist_dbj: dict[str, str] = {}
    failed_batches: list[dict] = []
    batch_size = 20
    for i in range(0, len(hist_mods), batch_size):
        batch = hist_mods[i:i + batch_size]
        try:
            got = extract_module_dbj(batch, env)
            hist_dbj.update(got)
        except Exception as e:
            failed_batches.append({"start": i, "mods": batch, "error": str(e)[:200]})

    # Group historical theorems by De Bruijn SHA-256
    by_hash: dict[str, list[str]] = collections.defaultdict(list)
    for cname, h in sorted(hist_dbj.items()):
        by_hash[h].append(cname)
    hist_dup_groups = {h: names for h, names in sorted(by_hash.items()) if len(names) > 1}

    # Check staged theorems (post-5K 26 + 6-family RR 61)
    staged_rows: list[dict] = []
    for fn in ("staging_ledger.jsonl", "rr_staging_ledger.jsonl"):
        p = STAGE / fn
        if p.exists():
            for ln in p.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    staged_rows.append(json.loads(ln))

    staged_overlaps: list[dict] = []
    for row in staged_rows:
        dbj = row.get("four_lane", {}).get("debruijn_sha256")
        if dbj and dbj in by_hash:
            staged_overlaps.append({
                "staged_id": row["id"],
                "staged_name": row["dtbr_name"],
                "debruijn_sha256": dbj,
                "matches_historical": by_hash[dbj],
            })

    # Persist sorted canonical historical De Bruijn hash set for live Gate 3 pre-seeding
    hashes_path = STAGE / "historical_debruijn_hashes.json"
    hashes_path.write_text(json.dumps(sorted(by_hash.keys()), indent=2) + "\n", encoding="utf-8")

    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.228-HISTORICAL-DEBRUIJN-BACKFILL",
        "historical_hashes_file": str(hashes_path),
        "historical_hashes_sha256": sha256_file(hashes_path),
        "historical_modules_scanned": len(hist_mods),
        "failed_batches": len(failed_batches),
        "failed_batch_details": failed_batches,
        "historical_theorems_indexed": len(hist_dbj),
        "unique_historical_debruijn_hashes": len(by_hash),
        "internal_historical_dup_groups_count": len(hist_dup_groups),
        "internal_historical_dup_sample": [
            {"debruijn_sha256": h, "theorems": names}
            for h, names in list(hist_dup_groups.items())[:15]
        ],
        "staged_theorems_checked": len(staged_rows),
        "staged_vs_historical_overlaps_count": len(staged_overlaps),
        "staged_vs_historical_overlaps": staged_overlaps,
        "clean_zero_staged_overlaps": len(staged_overlaps) == 0,
    }
    out_path = STAGE / "historical_debruijn_audit_receipt.json"
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"DEBRUIJN_BACKFILL_DONE: mods={len(hist_mods)} failed_batches={len(failed_batches)} "
        f"hist_thms={len(hist_dbj)} unique_dbj={len(by_hash)} "
        f"hist_dup_groups={len(hist_dup_groups)} staged_checked={len(staged_rows)} "
        f"staged_overlaps={len(staged_overlaps)} receipt_sha256={sha256_file(out_path)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
