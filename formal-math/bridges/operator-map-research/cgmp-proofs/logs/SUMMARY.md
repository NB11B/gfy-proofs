# Final verification summary

C11 + GMP checker results.

- Modular equations: 9/9 proved for all coefficients; 0 failed. These are E4^(1/4), E4, E6, Delta, E2, Sigma1, theta3^2, eta^2, and the eta^2 series factor.
- Pushforward certificates: 1,415/1,415 checked and passed; 0 skipped, 0 failed.
  - 189 MATCH: the stored equation matches exactly.
  - 18 DIFF: proves a different valid equation; the stored fitted equation remains sample-verified.
  - 1,208 WORD_ONLY: no stored equation was available for comparison.
- Tamper tests: 17/17 rejected.
- C′ port: byte-identical output to C11 + GMP for both checkers; 17/17 tamper tests rejected.

## Certificates by file

| Certificate file | Checked | MATCH | DIFF | WORD_ONLY | FAILED |
|---|---:|---:|---:|---:|---:|
| certs/corpus_78.cert | 78 | 60 | 18 | 0 | 0 |
| certs/confirmed_736.cert | 736 | 0 | 0 | 736 | 0 |
| certs/open_123.cert | 123 | 123 | 0 | 0 | 0 |
| certs/last6.cert | 6 | 6 | 0 | 0 | 0 |
| certs/universality.cert | 352 | 0 | 0 | 352 | 0 |
| certs/modular_bridge.cert | 120 | 0 | 0 | 120 | 0 |
| Total | 1415 | 189 | 18 | 1208 | 0 |

## Caveats

- The q-expansion identities remain [literature].
- The induction over all possible operator words is a paper argument.
- Ore existence (the left Ore property) is proved in Lean.
