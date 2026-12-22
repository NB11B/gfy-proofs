# SHADOWS-SPACE-001 — Work Package 6.13 Spec: Deep `Odometer` Modular Carry Semantics

## 1. Purpose

After crossing **200+ locked artifacts** in **WP 9.12** (`GLOBAL-MANIFEST-204.json`), WP 6.13 closes out the standalone, Mathlib-free `Odometer` cross-domain reference case by proving the deep modular carry-semantics invariant $\mathrm{val}\;n\;(\mathrm{incDigits}\;n\;l) = (\mathrm{val}\;n\;l + 1) \bmod n^{|l|}$ and the `n = 0` boundary counterexample.

## 2. Results

| check | lean_rc | axioms_ok | expected |
| --- | ---: | --- | --- |
| `DTBRCrossDomainWP613.val_lt_pow` | `0` | `True` | admitted |
| `DTBRCrossDomainWP613.val_incDigits_mod` | `0` | `True` | admitted |
| `DTBRCrossDomainWP613.incDigits_zero_base_counterexample` | `0` | `True` | admitted |
| `bad_val_incDigits_no_mod` | `1` | `False` | rejected (`rc != 0`) |

- **Exhaustive exact sweep:** `137/137` rows across `b ∈ {2, 3, 4}` × `len ∈ {1, 2, 3}` passed exact modular equality.
- **Determinism:** `PYTHONHASHSEED=11` and `PYTHONHASHSEED=999` produced byte-identical JSON (`d7926834fe36e531996f69e154522d7bc5c2f7665e3c7da06ba28c7eb1ab20c2`) and candidate sequence SHA-256 (`e4bc51155f7ec362db2d9f319df9655678ebf8400ccfb9452b87ca3f5d4df46e`).
- **Immutability:** `make -f Makefile.all204 verify-all-204` exited `0` (`204/204 SHA-256 verified`); all `207` protected files (`204` locked + `3` WP 9.12 runners) verified unchanged.
