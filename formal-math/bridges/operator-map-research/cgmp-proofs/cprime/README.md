# C′ proof checker sources

These sources need the C′ big-rational compiler from NB11B/shadows-v3, branch `cprime/big-rationals` (`vendor/cprime/`), and compile with `--legacy-reduced`.

The runner is preserved unchanged. It expects the compiler and a `proofs/` subdirectory under `/workspace/cprime-compiler`, the certificates under `/workspace/research/cgmp-proofs/certs/`, and the local helper `proofs/run_tamper_tests_cprime.py`.
