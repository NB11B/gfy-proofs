# PROOFEVOLVE-RECEIPT-001 — Work Package 7.7: `24`-Theorem Live Corpus Scale-Up

> **Harness:** `Work/shadows-gen2-successor/proofevolve_corpus_scale_harness.py`
> **Receipts JSON:** `Work/shadows-gen2-successor/proofevolve_corpus_scale_receipts.json`
> **Held-out corpus:** `Work/formal-math/proofevolve_scale_corpus/` (`24` Mathlib-free `.lean` files)
> **Run status:** `python3 proofevolve_corpus_scale_harness.py` — exit code `0` (`wall=41.36s`)

## 1. Category Summary Table (Live Lean 4.37.1 `#print axioms` + Live `cprime-standalone`)

| Category | Count | Arm A (adm/rej) | Arm B (adm/rej) | Failure / Contrast |
| --- | ---: | --- | --- | --- |
| `valid_chain` | 6 | `6/0` | `6/0` | clean depth 3–5 chain |
| `valid_diamond` | 4 | `4/0` | `4/0` | shared premise `P`, unique `4/4` |
| `valid_wrapper` | 4 | `4/0` | `4/0` | pure-kernel `decide`/`rfl` |
| `direct_sorry` | 2 | **`0/2`** | `0/2` | `sorryAx` (caught by Arm A) |
| `direct_axiom` | 2 | **`0/2`** | **`2/0`** | `ax1`/`ax2` (missed by Arm B) |
| `direct_native_decide` | 2 | **`0/2`** | `0/2` | `._native.native_decide.ax_*` (caught by Arm A) |
| `transitive_taint` | 2 | **`0/2`** | **`2/0`** | helper taint hidden from wrapper grep (missed by Arm B) |
| `fraction_distractor` | 2 | **`0/2`** | **`2/0`** | live `C′` mismatch `505/162!=505/163`, `4061/6432!=4061/6433` (missed by Arm B) |

- **Arm A total:** **`14/24` admitted, `10/24` rejected (`exact 14/10 split: True`)**
- **Arm B total:** **`20/24` admitted (`6` false admissions)**
- **Valid diamond (`V_diam_j`):** `closed=True`, `nodes=4/4` (zero double-counting), `rho=1`, `unfin=0`
- **Distractors:** `dist_l closed=False (unfin=1)`, `dist_r closed=False (unfin=1)` (`0` false closures)

## 2. Immutability Verification

- All **`69/69`** prior locked files (`66` manifest + `3` WP 9.3) matched pre == post SHA-256 byte-for-byte.
- `make -f Makefile.all66 verify-all-66` exited `0` (`66/66` SHA-256 verified, `verify_all_54.py` `rc=0`, WP 7.4/7.5/7.6 live replays all `rc=0`).
