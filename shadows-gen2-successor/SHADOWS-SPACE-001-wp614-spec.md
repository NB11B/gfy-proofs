# SHADOWS-SPACE-001 — Work Package 6.14 Spec: Automated Higher-Order Operator Discovery

## 1. Pipeline (Enumerate → Filter → Lean 4 Verify)

Deterministic bounded AST enumerator over `8` base Order-1 operators (`doubleMid01`, `leakyOp`, `negateW0`, `projectToW0Sum`, `rotL`, `swap01`, `swap12`, `swap23`) and Order-2 combinators (`Comp`, `Iter`, `Conj`, `FreezeOrderSwap`):

- **Enumerated:** `112` candidates
- **Pruned (trivial identity or known base op):** `43`
- **Novel distinct operators discovered:** `53`
- **Commutator classification:** `10` commuting pairs, `18` non-commuting pairs
- **Honest missing link:** Dyadic `doubleMid01` iteration cannot reach exact `(2/3, 1/3, 0, 0)` → logged `UNFINISHED` (`3 ∤ 2^d`)

## 2. Lean 4 Verification (`discovered_order2_identities.lean`)

| discovered_theorem | lean_rc | axioms_ok |
| --- | ---: | --- |
| `DTBRAutoMetaV1.conj_swap12_by_swap01_eq_swap02` | `0` | `True` |
| `DTBRAutoMetaV1.doubleMid01_idempotent_w0` | `0` | `True` |
| `DTBRAutoMetaV1.comp_swap01_swap12_order3` | `0` | `True` |
| `DTBRAutoMetaV1.swap01_swap23_commute_all` | `0` | `True` |
| `DTBRAutoMetaV1.omega_conserved_conj_swap23_swap01` | `0` | `True` |

## 3. Determinism & Immutability

- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`e105899d445b9313e2480ceb079501a30fd680c6f5915b111be641716a101219`) and candidate sequence SHA-256 (`7cc0577e6ca7a2952f6645f06bd230336ccf03a30cd7b4f076e3d999342a4f05`).
- **Float/RNG freedom:** Static AST confirmed `0` floats / `0` RNG.
- **Immutability:** `make -f Makefile.all212 verify-all-212` exited `0` (`212/212 SHA-256 verified`); all `215` protected files (`212` locked + `3` WP 9.13 runners) verified unchanged.
