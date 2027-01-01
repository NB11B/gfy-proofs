# C′ proof checker sources

These sources need the C′ big-rational compiler from NB11B/shadows-v3, branch `cprime/big-rationals` (`vendor/cprime/`), and compile with `--legacy-reduced`.

The runner is preserved unchanged. It expects the compiler and a `proofs/` subdirectory under `/workspace/cprime-compiler`, the certificates under `/workspace/research/cgmp-proofs/certs/`, and the local helper `proofs/run_tamper_tests_cprime.py`.

## Hypergeometric proof pair

`hypergeom_proofs.cprime` and `hypergeom_tampered.cprime` build with the default profile (`bin/cprime FILE.cprime`), not `--legacy-reduced`, because they use operations that profile does not allow. As of 2027-01-01, a failed check makes a program exit with status 1. The proofs exit 0, and the tampered copy must exit 1. `run_all_cprime.sh` checks that exit code and compares each output with its `.out` file.
