#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.195) — Depth Falsification: RNS×DAG Aliasing & DAG v8 Integrity.

Tests:
  1. `rns_dag_drop_bitceiling_guard`: drops `g.bitCeiling < P_mod` in Lean 4 against
     `SeamRNSWeightedDAG` (tries to prove `0 = 7` from `0 % 7 = 7 % 7`) -> must fail (`rc != 0`).
  2. `dag_v8_rejects_cycle`: runs DAG extractor logic against a synthetic `A -> B -> A` cycle
     -> must reject cleanly (`AssertionError`).
  3. `dag_v8_rejects_missing_import`: runs DAG extractor logic against `import MissingMod`
     -> must reject cleanly (`AssertionError`).

Zero floats, zero RNG, byte-identical across PYTHONHASHSEED=11 and 999.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile
from collections import deque

HERE = pathlib.Path(__file__).resolve().parent
LEAN = "/home/nb11bdev/.elan/bin/lean"
OLEAN = "/tmp/dtbr_spine_olean"
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", re.MULTILINE)


def check_dag_dir(d: pathlib.Path) -> None:
    files = sorted(f for f in d.rglob("*.lean") if not f.name.startswith("lakefile"))
    modules = {f.stem: f for f in files}
    indeg = {m: 0 for m in modules}
    adj = {m: [] for m in modules}
    for mod, path in sorted(modules.items()):
        for imp in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            assert imp in modules, f"External/missing import {imp} in {mod}"
            adj[imp].append(mod)
            indeg[mod] += 1
    q = deque(sorted(m for m in modules if indeg[m] == 0))
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in sorted(adj[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    assert len(order) == len(modules), "Cycle detected in Lean import graph!"


def main() -> int:
    env = os.environ.copy()
    env["LEAN_PATH"] = OLEAN
    with tempfile.TemporaryDirectory() as td:
        tdir = pathlib.Path(td)

        # 1. Lean control dropping g.bitCeiling < P_mod
        bad = tdir / "bad_alias.lean"
        bad.write_text(
            "import SeamRNSWeightedDAG\n"
            "open AdapterWeightedDAG SeamRNSWeightedDAG\n"
            "def g : WeightedDAG := { n_vars := 1, frontier_width := 3, node_count := 9, bits_per_node := 1, h_nodes_bound := by decide }\n"
            "theorem bad : (0 : Nat) = 7 := rns_recovers_dag_total_bits g 7 0 7 (by decide) (by decide) (by decide) (by decide)\n",
            encoding="utf-8",
        )
        r = subprocess.run([LEAN, str(bad)], env=env, capture_output=True, text=True, timeout=None)
        lean_rej = (r.returncode != 0)
        print(f"  rns_dag_drop_bitceiling_guard : rc={r.returncode} rejected={lean_rej}")

        # 2. Cycle rejection
        cdir = tdir / "cycle"
        cdir.mkdir()
        (cdir / "A.lean").write_text("import B\n", encoding="utf-8")
        (cdir / "B.lean").write_text("import A\n", encoding="utf-8")
        try:
            check_dag_dir(cdir)
            cycle_rej = False
        except AssertionError:
            cycle_rej = True
        print(f"  dag_v8_rejects_cycle          : rejected={cycle_rej}")

        # 3. Missing-import rejection
        mdir = tdir / "missing"
        mdir.mkdir()
        (mdir / "C.lean").write_text("import MissingMod\n", encoding="utf-8")
        try:
            check_dag_dir(mdir)
            missing_rej = False
        except AssertionError:
            missing_rej = True
        print(f"  dag_v8_rejects_missing_import : rejected={missing_rej}")

    all_ok = lean_rej and cycle_rej and missing_rej
    receipt = {
        "ticket": "SHADOWS-SPACE-001-WP6.195-RNS-DAG-NEG",
        "float_free": True,
        "rng_free": True,
        "all_rejected": all_ok,
        "rns_dag_drop_bitceiling_rc": r.returncode,
        "rns_dag_drop_bitceiling_rejected": lean_rej,
        "cycle_rejected": cycle_rej,
        "missing_import_rejected": missing_rej,
    }
    out = HERE / "dtbr_wp6195_rns_dag_neg_receipts.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"WP6195_RNS_DAG_NEG: all_rejected={all_ok} sha256={hashlib.sha256(out.read_bytes()).hexdigest()}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
