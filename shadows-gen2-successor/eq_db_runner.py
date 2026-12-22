#!/usr/bin/env python3
"""SHADOWS-SPACE-001 — Continuous Equation Database & Backchecker (`eq_db_runner.py`).

Pure Python stdlib (zero floats, zero RNG, zero timestamps; byte-identical across PYTHONHASHSEED).
Modes:
  --seed       : Seed canonical `equations_db.jsonl` from the latest `dtbr_rosetta_stone_v*.json`
                 and `GLOBAL-MANIFEST-*.json` (1 line per entry, sorted by ID).
  --backcheck  : Audit EVERY record for file existence, live SHA-256 vs manifest lock,
                 duplicate IDs/rosetta_ids, and VERIFIED vs REFUTED contradictions.
  --query      : Filter entries by --domain, --status, or --grep substring.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import pathlib
import re

BASE_DIR = pathlib.Path(__file__).resolve().parent
DB_PATH = BASE_DIR / "equations_db.jsonl"
RECEIPT_PATH = BASE_DIR / "dtbr_eq_db_backcheck_receipt.json"


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


LEGACY_LEAN_ALIASES = {
    "odometer_mod_carry.lean": "odometer_carry_semantics.lean",
}


def resolve_lean_path(raw: str, manifest_by_base: dict[str, tuple[str, str]]) -> tuple[pathlib.Path | None, str]:
    p = pathlib.Path(raw)
    if p.exists():
        return p, sha256_file(p)
    base = LEGACY_LEAN_ALIASES.get(p.name, p.name)
    if base in manifest_by_base:
        mp, msha = manifest_by_base[base]
        return pathlib.Path(mp), msha
    return None, ""


def cmd_seed(out_path: pathlib.Path) -> int:
    rosetta_path = latest_versioned("dtbr_rosetta_stone_v*.json", r"_v(\d+)_.*\.json$")
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    rosetta = json.loads(rosetta_path.read_text(encoding="utf-8"))
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    manifest_by_base: dict[str, tuple[str, str]] = {}
    for e in manifest.get("files", []):
        ep = pathlib.Path(e["path"])
        if not ep.is_absolute():
            ep = BASE_DIR / ep
        manifest_by_base[ep.name] = (str(ep), e["sha256"])

    rows = []
    for idx, entry in enumerate(rosetta.get("entries", []), start=1):
        lean_raw = entry.get("lean_file", "")
        resolved, sha = resolve_lean_path(lean_raw, manifest_by_base)
        row = {
            "id": f"EQ-{idx:04d}",
            "rosetta_id": entry.get("id", f"entry_{idx}"),
            "domain": entry.get("math_domain", "Uncategorized"),
            "statement": entry.get("classical_analog", ""),
            "dtbr_name": entry.get("dtbr_name", ""),
            "lean_file": str(resolved) if resolved else lean_raw,
            "lean_theorems": list(entry.get("lean_theorems", [])),
            "work_packages": list(entry.get("work_packages", [])),
            "four_lane": entry.get("four_lane_readout", {}),
            "scope": "UNIVERSAL",
            "status": "VERIFIED" if resolved and sha else "UNRESOLVED_PATH",
            "sha256_source": sha,
        }
        rows.append(row)

    rows.sort(key=lambda r: r["id"])
    text = "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in rows) + "\n"
    out_path.write_text(text, encoding="utf-8")
    print(f"EQ_DB_SEED_OK: source={rosetta_path.name} manifest={manifest_path.name} rows={len(rows)} sha256={sha256_file(out_path)}")
    return 0


def cmd_backcheck(db_path: pathlib.Path, receipt_path: pathlib.Path) -> int:
    manifest_path = latest_versioned("GLOBAL-MANIFEST-*.json", r"MANIFEST-(\d+)\.json$")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_sha_by_base: dict[str, str] = {
        pathlib.Path(e["path"]).name: e["sha256"] for e in manifest.get("files", [])
    }

    lines = [ln for ln in db_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    rows = [json.loads(ln) for ln in lines]

    seen_ids: set[str] = set()
    seen_rids: dict[str, str] = {}
    dup_ids: list[str] = []
    dup_rids: list[str] = []
    contradictions: list[str] = []
    missing_files: list[str] = []
    sha_mismatches: list[str] = []
    not_in_manifest: list[str] = []

    for r in rows:
        eid = r["id"]
        rid = r["rosetta_id"]
        if eid in seen_ids:
            dup_ids.append(eid)
        seen_ids.add(eid)
        if rid in seen_rids:
            dup_rids.append(rid)
            if seen_rids[rid] != r["status"]:
                contradictions.append(rid)
        seen_rids[rid] = r["status"]

        fp = pathlib.Path(r["lean_file"])
        if not fp.exists():
            missing_files.append(f"{eid}:{fp}")
            continue
        live_sha = sha256_file(fp)
        if live_sha != r["sha256_source"]:
            sha_mismatches.append(f"{eid}:{fp.name}")
        base = fp.name
        if base in manifest_sha_by_base:
            if live_sha != manifest_sha_by_base[base]:
                sha_mismatches.append(f"{eid}:manifest:{base}")
        else:
            not_in_manifest.append(f"{eid}:{base}")

    all_ok = not (dup_ids or dup_rids or contradictions or missing_files or sha_mismatches or not_in_manifest)
    receipt = {
        "ticket": "SHADOWS-SPACE-001-EQ-DB-BACKCHECK",
        "float_free": True,
        "rng_free": True,
        "manifest": manifest_path.name,
        "db_path": str(db_path),
        "db_sha256": sha256_file(db_path),
        "total_records": len(rows),
        "verified_records": sum(1 for r in rows if r["status"] == "VERIFIED"),
        "dup_ids": dup_ids,
        "dup_rosetta_ids": dup_rids,
        "contradictions": contradictions,
        "missing_files": missing_files,
        "sha_mismatches": sha_mismatches,
        "not_in_manifest": not_in_manifest,
        "all_ok": all_ok,
    }
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"EQ_DB_BACKCHECK: records={len(rows)} verified={receipt['verified_records']} "
        f"missing={len(missing_files)} mismatches={len(sha_mismatches)} "
        f"not_in_manifest={len(not_in_manifest)} all_ok={all_ok} "
        f"sha256={sha256_file(receipt_path)}"
    )
    return 0 if all_ok else 1


def cmd_query(db_path: pathlib.Path, domain: str | None, status: str | None, grep: str | None) -> int:
    rows = [json.loads(ln) for ln in db_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    hits = []
    for r in rows:
        if domain and domain.lower() not in r["domain"].lower():
            continue
        if status and r["status"] != status:
            continue
        if grep and grep.lower() not in json.dumps(r, ensure_ascii=False).lower():
            continue
        hits.append(r)
    for r in hits:
        print(f"{r['id']}  [{r['status']}]  {r['rosetta_id']}  ({r['domain']})")
    print(f"QUERY_HITS: {len(hits)}/{len(rows)}")
    return 0


def cmd_add(db_path: pathlib.Path, spec_path: pathlib.Path) -> int:
    import sys
    sys.path.insert(0, str(BASE_DIR))
    import dtbr_cprime_autopilot as ap  # noqa: E402

    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    lean_file = pathlib.Path(spec["lean_file"])
    theorems = list(spec["lean_theorems"])
    env = os.environ.copy()
    env["LEAN_PATH"] = ap.OLEAN

    ax = ap.check_axioms(lean_file, theorems, env)
    drop = ap.check_hypothesis_drop(spec["drop_name"], spec["drop_code"], env)
    status = "VERIFIED" if (ax["ok"] and drop["rejected"]) else "REFUTED"

    lines = [ln for ln in db_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    rows = [json.loads(ln) for ln in lines]
    next_idx = len(rows) + 1
    row = {
        "id": spec.get("id", f"EQ-{next_idx:04d}"),
        "rosetta_id": spec["rosetta_id"],
        "domain": spec["domain"],
        "statement": spec["statement"],
        "dtbr_name": spec.get("dtbr_name", theorems[0] if theorems else ""),
        "lean_file": str(lean_file),
        "lean_theorems": theorems,
        "work_packages": list(spec.get("work_packages", [])),
        "four_lane": spec.get("four_lane", {}),
        "scope": spec.get("scope", "UNIVERSAL"),
        "status": status,
        "sha256_source": sha256_file(lean_file) if lean_file.exists() else "",
    }
    rows.append(row)
    rows.sort(key=lambda r: r["id"])
    db_path.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in rows) + "\n",
        encoding="utf-8",
    )
    print(f"EQ_DB_ADD: id={row['id']} status={status} axioms_ok={ax['ok']} drop_rej={drop['rejected']} rows={len(rows)}")
    return 0 if status == "VERIFIED" else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", action="store_true")
    ap.add_argument("--backcheck", action="store_true")
    ap.add_argument("--query", action="store_true")
    ap.add_argument("--add", type=pathlib.Path, default=None)
    ap.add_argument("--db", type=pathlib.Path, default=DB_PATH)
    ap.add_argument("--receipt-out", type=pathlib.Path, default=RECEIPT_PATH)
    ap.add_argument("--domain", type=str, default=None)
    ap.add_argument("--status", type=str, default=None)
    ap.add_argument("--grep", type=str, default=None)
    args = ap.parse_args()
    if args.seed:
        return cmd_seed(args.db)
    if args.backcheck:
        return cmd_backcheck(args.db, args.receipt_out)
    if args.query:
        return cmd_query(args.db, args.domain, args.status, args.grep)
    if args.add:
        return cmd_add(args.db, args.add)
    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
