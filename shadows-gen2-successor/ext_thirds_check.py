#!/usr/bin/env python3
"""Companion exact-rational checker for SHADOWS-SPACE-001 Work Package 6.1.

Checks the unfinished-binary thirds recurrence (mu_a = 2*mu_b, limit 2/3 : 1/3)
and Outcome B (no-go for finite D-only Return + fiber counterexample) using
exact fractions.Fraction only (zero floats). Also verifies SHA-256 integrity
of all 19 prior locked files in Work/shadows-gen2-successor/.
"""

from __future__ import annotations

import hashlib
import pathlib
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent

LOCKED_HASHES: dict[str, str] = {
    "SHADOWS-SPACE-001-index.md": "657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a",
    "SHADOWS-SPACE-001-phase1-rational.md": "5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5",
    "SHADOWS-SPACE-001-phase2-composition.md": "8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59",
    "SHADOWS-SPACE-001-phase3-analytic.md": "ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8",
    "SHADOWS-SPACE-001-phase4-regimes.md": "608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d",
    "SHADOWS-SPACE-001-phase5-sep-zero.md": "d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e",
    "ext_sep_zero_test.py": "ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009",
    "SHADOWS-SPACE-001-phase5-composition-ext.md": "4f25028858a4cf39888cea58f26db21276dba36c1213e253fe82d5e4d27be3e9",
    "ext_composition_test.py": "430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e",
    "SHADOWS-SPACE-001-phase5-series-tail.md": "c9d71ff724b9d9670b01e099853281137c7ffd4c8d11e132b0657acd9de33fbe",
    "ext_series_tail_test.py": "5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94",
    "SHADOWS-SPACE-001-phase5-arctan-rem.md": "6b31de2940d72528429815ff31774931df117ff72674b47bf434d0cbdab6c266",
    "ext_arctan_rem_test.py": "960a2ecb9b841a79a3e2bce8073c5a59f0b76e67b84e9d5f0f334e4c41ee4587",
    "SHADOWS-SPACE-001-phase5-cprime-parity.md": "f532b37ea58c13dcccbe04b610ac888d214c10a10333e1881eca23efcc595b40",
    "ext_cprime_parity_test.py": "9cd5a59cc883ba439b575b2ab1d057e7486fc891a9e89aad0a2cf1c51201bbf0",
    "SHADOWS-SPACE-001-phase5-branch-bit.md": "3269b7f6702b6b793cb7f31bd1e6f545043d2a05dc3d074cd999a6fab464162f",
    "ext_branch_bit_test.py": "7e2171f671cb72b6fce0eae2dedcddf33672d633dfda7c6b10ca1db4e9ef20e7",
    "SHADOWS-SPACE-001-phase5-trig-certs.md": "c721d1977cc1d2923cc8e68e023526ae35215df61718ee4e0bd4b4edd6371a3e",
    "ext_trig_certs_test.py": "34f641c0f47f06d7b4e8155233dd8d11ddeb117e2b02aa244d237ca77edcdb39",
}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_locked_hashes() -> dict[str, str]:
    actual: dict[str, str] = {}
    for name, expected in LOCKED_HASHES.items():
        digest = sha256_file(HERE / name)
        if digest != expected:
            raise AssertionError(f"READ-ONLY VIOLATION on {name}: expected {expected}, got {digest}")
        actual[name] = digest
    return actual


def main() -> int:
    pre = verify_locked_hashes()
    # Recurrence over exact rationals (depths 0..16)
    mu_a, mu_b, mu_u = Q(0), Q(0), Q(1)
    states: list[tuple[Q, Q, Q]] = []
    for n in range(17):
        states.append((mu_a, mu_b, mu_u))
        assert mu_a + mu_b + mu_u == Q(1), f"conservation failed at {n}"
        assert mu_a == 2 * mu_b, f"2:1 failed at {n}"
        assert mu_u == Q(1, 4**n), f"unfinished mass failed at {n}"
        assert Q(2, 3) - mu_a == Q(2, 3 * (4**n)), f"gap_a failed at {n}"
        assert Q(1, 3) - mu_b == Q(1, 3 * (4**n)), f"gap_b failed at {n}"
        if n >= 1:
            assert mu_a / (mu_a + mu_b) == Q(2, 3)
            assert mu_b / (mu_a + mu_b) == Q(1, 3)
        mu_a, mu_b, mu_u = mu_a + Q(1, 2) * mu_u, mu_b + Q(1, 4) * mu_u, Q(1, 4) * mu_u

    # Exact table check (depths 0..4)
    assert states[0] == (Q(0), Q(0), Q(1))
    assert states[1] == (Q(1, 2), Q(1, 4), Q(1, 4))
    assert states[2] == (Q(5, 8), Q(5, 16), Q(1, 16))
    assert states[3] == (Q(21, 32), Q(21, 64), Q(1, 64))
    assert states[4] == (Q(85, 128), Q(85, 256), Q(1, 256))

    # No-go: 3 never divides 2^d for d in 0..64
    for d in range(65):
        assert (2**d) % 3 != 0

    # Fiber counterexample: depth 1 vs depth 2 share 2:1 ratio frame, differ on u and mu_a
    h1, h2 = states[1], states[2]
    assert (h1[0] == 2 * h1[1]) and (h2[0] == 2 * h2[1])
    assert h1[2] != h2[2] and h1[0] != h2[0]

    post = verify_locked_hashes()
    assert pre == post
    print("ext_thirds_check: PASS (depths 0..16, table 0..4, 3∤2^d for d=0..64, fiber H1 vs H2)")
    print(f"Read-only SHA-256 verification (pre == post): {len(post)}/{len(post)} locked files unchanged")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
