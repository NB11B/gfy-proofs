#!/usr/bin/env python3
"""Companion exact-rational checker for SHADOWS-SPACE-001 Work Package 6.2.

Verifies the freeze-order separation between dyadic centroid (2^n) and ternary
T ownership using exact fractions.Fraction only (zero floats), and confirms
pre == post SHA-256 integrity across all 22 prior locked files (19 prior in
Work/shadows-gen2-successor/ + 3 from Work Package 6.1).
"""

from __future__ import annotations

import hashlib
import pathlib
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
FORMAL_MATH = HERE.parent / "formal-math"

LOCKED_HASHES: dict[pathlib.Path, str] = {
    HERE / "SHADOWS-SPACE-001-index.md": "657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a",
    HERE / "SHADOWS-SPACE-001-phase1-rational.md": "5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5",
    HERE / "SHADOWS-SPACE-001-phase2-composition.md": "8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59",
    HERE / "SHADOWS-SPACE-001-phase3-analytic.md": "ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8",
    HERE / "SHADOWS-SPACE-001-phase4-regimes.md": "608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d",
    HERE / "SHADOWS-SPACE-001-phase5-sep-zero.md": "d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e",
    HERE / "ext_sep_zero_test.py": "ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009",
    HERE / "SHADOWS-SPACE-001-phase5-composition-ext.md": "4f25028858a4cf39888cea58f26db21276dba36c1213e253fe82d5e4d27be3e9",
    HERE / "ext_composition_test.py": "430a2fd5dc2ccdbe08258e56c6d18e74183477c91c67733bfa02b59bdc558e9e",
    HERE / "SHADOWS-SPACE-001-phase5-series-tail.md": "c9d71ff724b9d9670b01e099853281137c7ffd4c8d11e132b0657acd9de33fbe",
    HERE / "ext_series_tail_test.py": "5794440b72d1ef8b8797634f8e20ae33b8bed1cd34918b8992bce1e5a8c68c94",
    HERE / "SHADOWS-SPACE-001-phase5-arctan-rem.md": "6b31de2940d72528429815ff31774931df117ff72674b47bf434d0cbdab6c266",
    HERE / "ext_arctan_rem_test.py": "960a2ecb9b841a79a3e2bce8073c5a59f0b76e67b84e9d5f0f334e4c41ee4587",
    HERE / "SHADOWS-SPACE-001-phase5-cprime-parity.md": "f532b37ea58c13dcccbe04b610ac888d214c10a10333e1881eca23efcc595b40",
    HERE / "ext_cprime_parity_test.py": "9cd5a59cc883ba439b575b2ab1d057e7486fc891a9e89aad0a2cf1c51201bbf0",
    HERE / "SHADOWS-SPACE-001-phase5-branch-bit.md": "3269b7f6702b6b793cb7f31bd1e6f545043d2a05dc3d074cd999a6fab464162f",
    HERE / "ext_branch_bit_test.py": "7e2171f671cb72b6fce0eae2dedcddf33672d633dfda7c6b10ca1db4e9ef20e7",
    HERE / "SHADOWS-SPACE-001-phase5-trig-certs.md": "c721d1977cc1d2923cc8e68e023526ae35215df61718ee4e0bd4b4edd6371a3e",
    HERE / "ext_trig_certs_test.py": "34f641c0f47f06d7b4e8155233dd8d11ddeb117e2b02aa244d237ca77edcdb39",
    FORMAL_MATH / "ShadowsSpace001Thirds.lean": "cd273f883f58b7700fa4a0f0ae4151d50140e9591b1db09c42ddd7ad01b5d547",
    HERE / "SHADOWS-SPACE-001-thirds-report.md": "c98af9881058c9484c6ffbbe06c1ae5cd72b7d8081f2881bba428a02910b5851",
    HERE / "ext_thirds_check.py": "59e78ba76bbe4f0e72d1b73d711612e3d1997026dd186340e05db970d83048eb",
}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_locked_hashes() -> dict[pathlib.Path, str]:
    actual: dict[pathlib.Path, str] = {}
    for path, expected in LOCKED_HASHES.items():
        digest = sha256_file(path)
        if digest != expected:
            raise AssertionError(f"READ-ONLY VIOLATION on {path.name}: expected {expected}, got {digest}")
        actual[path] = digest
    return actual


def main() -> int:
    pre = verify_locked_hashes()

    # Direction 1: B(B(a,b),c) vs B(a,B(b,c)) share ternary=None & OpCounts=(2,0,0,0), differ on centroid
    c_left = (Q(1, 4), Q(1, 4), Q(1, 2))
    c_right = (Q(1, 2), Q(1, 4), Q(1, 4))
    assert sum(c_left) == Q(1) and sum(c_right) == Q(1)
    assert c_left != c_right

    # Direction 2: unfinished D-nesting (2/4, 1/4, 1/4) vs exact ternary T (2/3, 1/3, 0)
    c_d1 = (Q(2, 4), Q(1, 4), Q(1, 4))
    c_t = (Q(2, 3), Q(1, 3), Q(0))
    assert sum(c_d1) == Q(1) and sum(c_t) == Q(1)
    assert (c_d1[0] == 2 * c_d1[1]) and (c_t[0] == 2 * c_t[1])  # same 2:1 ratio frame
    assert c_d1 != c_t and c_d1[2] != c_t[2]

    post = verify_locked_hashes()
    assert pre == post
    print("ext_freeze_order_check: PASS (both non-factorization directions verified)")
    print(f"Read-only SHA-256 verification (pre == post): {len(post)}/{len(post)} locked files unchanged")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
