#!/usr/bin/env python3
"""SHADOWS-SPACE-001 Phase 5 Standalone Protocol Extension (Option A).

Covers all four Phase 2 composition fiber failures outside the frozen D/T/B/R
rules AND explicitly outside the Phase 4 six-condition gate (which blocks
adding a stage table, retained-receipt map, or owner-to-stage index inside the
frozen rule set):
  1. Handoff identity (rejects retagged unrelated 2/6 packet, renamed handle,
     and empty owner/root/receipt lists; authenticates strictly against the
     issued handle for that stage).
  2. Owner isolation (distinct ownership + explicit loan counts so closing the
     first loan never drops the second consumer's hold; rejects aliased owners
     and foreign loan claims).
  3. Atomic refusal (refuses early producer unwind before mutating graph state
     or accepted move log, tested for both 1 and 2 outstanding holds).
  4. Retention after return_fan (preserves live external references and keeps
     stage-tagged receipts queryable in the extension archive even though
     frozen Live.return_fan deletes them from state(w)).

Read-only boundary: leaves SHADOWS-SPACE-001-index.md, Phases 1-4, and both
Option B artifacts untouched (verified by SHA-256 pre == post).
"""

from __future__ import annotations

import hashlib
import pathlib
import secrets
import sys
from dataclasses import dataclass
from typing import Any

HERE = pathlib.Path(__file__).resolve().parent
REPLAY_DIR = HERE.parent / "shadow_ontology_replay"
sys.path.insert(0, str(REPLAY_DIR))

import v2_composition as v2  # noqa: E402

EXTENSION_TAG = "EXT-PHASE5-COMPOSITION-OUTSIDE-DTBR-AND-PHASE4-GATE"

LOCKED_HASHES: dict[str, str] = {
    "SHADOWS-SPACE-001-index.md": "657efcd8b65bb8608aeb518279c62406e55f9f47767b90b17acd889f13c3492a",
    "SHADOWS-SPACE-001-phase1-rational.md": "5de2a13019b1dca7c8596c173131f11c3104d5f78a33041546a0c675428d2ff5",
    "SHADOWS-SPACE-001-phase2-composition.md": "8464d59b03529b9c7ee5aeb7afc0c4e6a338cd2b9484b4da89229999a62a0c59",
    "SHADOWS-SPACE-001-phase3-analytic.md": "ab3ba72745285bb0449e459444910696f8ed097edc6050c64f4136d04371a8e8",
    "SHADOWS-SPACE-001-phase4-regimes.md": "608a7294f480736c88eb8184b5afcaacae93083884a2872a46677d4af5bd922d",
    "SHADOWS-SPACE-001-phase5-sep-zero.md": "d7ddfc7a5c46f7d562f52b6dfae0b0487953f5825984eeb793d2a3eeee6d588e",
    "ext_sep_zero_test.py": "ee7bf8952e5683c121d19bf30a8128ac2ccb9707cb3e74502c8b17ebcdeb0009",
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


class ProtocolHandoffError(Exception):
    pass


class ProtocolOwnershipError(Exception):
    pass


class ProtocolEarlyUnwindError(Exception):
    pass


@dataclass(frozen=True)
class RetainedFan:
    stage_id: str
    parent: int
    exits: frozenset[int]
    op: str


@dataclass(frozen=True)
class StageHandle:
    stage_id: str
    token: str
    owners: tuple[int, ...]
    roots: tuple[int, ...]
    receipts: tuple[tuple[int, frozenset[int]], ...]


class ProtocolWorld:
    """Standalone extension wrapper around frozen CountedLive.

    Explicitly hosts the three extension maps outside D/T/B/R:
      - issued_handles: stage_id -> StageHandle
      - owner_stage / loan_counts: owner isolation and concurrent hold counts
      - retained_receipts: stage_id -> tuple[RetainedFan, ...]
    """

    def __init__(self) -> None:
        self.live = v2.CountedLive()
        self.issued_handles: dict[str, StageHandle] = {}
        self.owner_stage: dict[int, str] = {}
        self.loan_counts: dict[str, dict[str, int]] = {}  # producer_stage -> {consumer_stage: count}
        self.retained_receipts: dict[str, list[RetainedFan]] = {}

    def snapshot(self) -> tuple[Any, tuple[str, ...]]:
        return (v2.state(self.live), tuple(self.live.moves))

    def split_double(self, parent: int, *, stage_id: str | None = None) -> tuple[int, int]:
        a, b = self.live.split(parent, 2)
        if stage_id is not None:
            self.retained_receipts.setdefault(stage_id, [])
        return (a, b)

    def build_2_over_6_stage(self, stage_id: str, seed_vertex: int | None = None) -> StageHandle:
        """Build a 2-numerator / 6-denominator packet and issue its handle."""
        if stage_id in self.issued_handles:
            raise ProtocolHandoffError(f"stage_id {stage_id!r} already registered")
        if seed_vertex is None:
            seed_vertex = self.live.seed()
        a, b = self.live.split(seed_vertex, 2)  # 2 numerator-branch seeds
        num_left, num_right = self.live.split(a, 2)  # 2 numerator leaves
        c, d, e = self.live.split(b, 3)
        d1, d2 = self.live.split(c, 2)
        d3, d4 = self.live.split(d, 2)
        d5, d6 = self.live.split(e, 2)
        owners = (num_left, num_right, d1, d2, d3, d4, d5, d6)
        receipts = tuple(sorted((p, frozenset(r.exits)) for p, r in self.live.fans.items() if p in {seed_vertex, a, b, c, d, e}))
        handle = StageHandle(
            stage_id=stage_id,
            token=secrets.token_hex(16),
            owners=owners,
            roots=(seed_vertex,),
            receipts=receipts,
        )
        self.issued_handles[stage_id] = handle
        self.loan_counts.setdefault(stage_id, {})
        for owner in owners:
            if owner in self.owner_stage:
                raise ProtocolOwnershipError(f"owner {owner} already bound to {self.owner_stage[owner]!r}")
            self.owner_stage[owner] = stage_id
        return handle

    def verify_handoff(self, handle: StageHandle, expected_stage_id: str) -> bool:
        """Authenticate strictly against the issued handle for expected_stage_id."""
        if not handle.owners:
            raise ProtocolHandoffError("empty owners list")
        if not handle.roots:
            raise ProtocolHandoffError("empty roots list")
        if not handle.receipts:
            raise ProtocolHandoffError("empty receipts list")
        if handle.stage_id != expected_stage_id:
            raise ProtocolHandoffError(f"stage_id mismatch: {handle.stage_id!r} != {expected_stage_id!r}")
        issued = self.issued_handles.get(expected_stage_id)
        if issued is None:
            raise ProtocolHandoffError(f"stage_id {expected_stage_id!r} not issued")
        if handle != issued:
            raise ProtocolHandoffError(f"handle token/payload does not match issued handle for {expected_stage_id!r}")
        return True

    def acquire_loan(self, producer_stage: str, consumer_stage: str, owner_vertex: int) -> None:
        """Bind a distinct owner vertex and increment consumer hold count."""
        if producer_stage not in self.issued_handles:
            raise ProtocolHandoffError(f"producer {producer_stage!r} not issued")
        existing = self.owner_stage.get(owner_vertex)
        if existing is not None:
            raise ProtocolOwnershipError(f"owner {owner_vertex} already owned by {existing!r}")
        self.owner_stage[owner_vertex] = consumer_stage
        holds = self.loan_counts.setdefault(producer_stage, {})
        holds[consumer_stage] = holds.get(consumer_stage, 0) + 1

    def release_loan(self, producer_stage: str, consumer_stage: str, owner_vertex: int) -> None:
        """Release only consumer_stage's loan; leave other consumers untouched."""
        if self.owner_stage.get(owner_vertex) != consumer_stage:
            raise ProtocolOwnershipError(f"foreign loan release: {owner_vertex} not owned by {consumer_stage!r}")
        holds = self.loan_counts.get(producer_stage, {})
        count = holds.get(consumer_stage, 0)
        if count <= 0:
            raise ProtocolOwnershipError(f"no active loan for {consumer_stage!r} on {producer_stage!r}")
        del self.owner_stage[owner_vertex]
        if count == 1:
            del holds[consumer_stage]
        else:
            holds[consumer_stage] = count - 1

    def unwind_stage(self, handle: StageHandle) -> None:
        """Atomic refusal: validate handoff and zero outstanding holds BEFORE any move."""
        self.verify_handoff(handle, handle.stage_id)
        holds = self.loan_counts.get(handle.stage_id, {})
        if holds:
            active = tuple(sorted(holds.items()))
            raise ProtocolEarlyUnwindError(
                f"cannot unwind {handle.stage_id!r}: active stage loans {active}"
            )
        # All guards passed -> unwind stage fans in reverse creation order
        for parent, exits in reversed(handle.receipts):
            if parent in self.live.fans:
                ok = self.live.return_fan(parent, set(exits))
                if not ok:
                    raise ProtocolEarlyUnwindError(f"return_fan blocked at parent {parent}")
                self.retained_receipts.setdefault(handle.stage_id, []).append(
                    RetainedFan(stage_id=handle.stage_id, parent=parent, exits=exits, op="R")
                )
        for owner in handle.owners:
            self.owner_stage.pop(owner, None)
        self.issued_handles.pop(handle.stage_id, None)

    def return_stage_fan(self, stage_id: str | None, parent: int, exits: set[int]) -> bool:
        """Execute frozen Live.return_fan and archive receipt only when stage-tagged."""
        exits_frozen = frozenset(exits)
        ok = self.live.return_fan(parent, exits)
        if ok and stage_id is not None:
            self.retained_receipts.setdefault(stage_id, []).append(
                RetainedFan(stage_id=stage_id, parent=parent, exits=exits_frozen, op="R")
            )
        return ok


def _capture_exc(fn) -> tuple[bool, str]:
    try:
        res = fn()
        return (True, repr(res))
    except Exception as exc:  # noqa: BLE001
        return (False, f"{type(exc).__name__}: {exc}")


def run_all_checks() -> list[tuple[str, str, str, bool]]:
    rows: list[tuple[str, str, str, bool]] = []

    def record(case: str, expected: str, observed: str, ok: bool) -> None:
        rows.append((case, expected, observed, ok))

    # --- 1. Handoff identity ---
    w1 = ProtocolWorld()
    z_root = w1.live.seed()
    z_handle = w1.build_2_over_6_stage("Z", seed_vertex=z_root)
    # Build an unrelated 2/6 packet ("DECOY") on disjoint leaves
    decoy_handle = w1.build_2_over_6_stage("DECOY")
    snap_before_h = w1.snapshot()

    # Genuine Z authenticates
    ok_genuine, _ = _capture_exc(lambda: w1.verify_handoff(z_handle, "Z"))
    # Retagged unrelated 2/6 packet spoofed as "Z"
    retagged_decoy = StageHandle(
        stage_id="Z",
        token=decoy_handle.token,
        owners=decoy_handle.owners,
        roots=decoy_handle.roots,
        receipts=decoy_handle.receipts,
    )
    ok_decoy, msg_decoy = _capture_exc(lambda: w1.verify_handoff(retagged_decoy, "Z"))
    # Renamed genuine Z handle spoofed as "OTHER"
    renamed_z = StageHandle(
        stage_id="OTHER",
        token=z_handle.token,
        owners=z_handle.owners,
        roots=z_handle.roots,
        receipts=z_handle.receipts,
    )
    ok_renamed, msg_renamed = _capture_exc(lambda: w1.verify_handoff(renamed_z, "OTHER"))
    # Empty owners / roots / receipts
    empty_owners = StageHandle("Z", z_handle.token, (), z_handle.roots, z_handle.receipts)
    empty_roots = StageHandle("Z", z_handle.token, z_handle.owners, (), z_handle.receipts)
    empty_receipts = StageHandle("Z", z_handle.token, z_handle.owners, z_handle.roots, ())
    ok_eo, _ = _capture_exc(lambda: w1.verify_handoff(empty_owners, "Z"))
    ok_er, _ = _capture_exc(lambda: w1.verify_handoff(empty_roots, "Z"))
    ok_ec, _ = _capture_exc(lambda: w1.verify_handoff(empty_receipts, "Z"))
    snap_after_h = w1.snapshot()

    record(
        "Handoff identity (genuine Z)",
        "PASS",
        f"accepted={ok_genuine}",
        ok_genuine and snap_before_h == snap_after_h,
    )
    record(
        "Handoff identity (retagged 2/6 decoy + renamed)",
        "REJECT both; state unchanged",
        f"decoy={msg_decoy.split(':')[0]}; renamed={msg_renamed.split(':')[0]}",
        (not ok_decoy) and (not ok_renamed) and snap_before_h == snap_after_h,
    )
    record(
        "Handoff identity (empty owners/roots/receipts)",
        "REJECT all 3; state unchanged",
        f"eo={not ok_eo}, er={not ok_er}, ec={not ok_ec}",
        (not ok_eo) and (not ok_er) and (not ok_ec) and snap_before_h == snap_after_h,
    )

    # --- 2. Owner isolation ---
    w2 = ProtocolWorld()
    z2_root = w2.live.seed()
    z2 = w2.build_2_over_6_stage("Z", seed_vertex=z2_root)
    owner_x, owner_y = 9001, 9002
    w2.acquire_loan("Z", "X", owner_x)
    w2.acquire_loan("Z", "Y", owner_y)
    snap_pre_alias = w2.snapshot()
    # Aliased owner rejected before any move
    ok_alias, msg_alias = _capture_exc(lambda: w2.acquire_loan("Z", "W", owner_x))
    # Foreign release rejected before any move
    ok_foreign, msg_foreign = _capture_exc(lambda: w2.release_loan("Z", "X", owner_y))
    # Close first consumer X -> Y's hold must stay intact
    w2.release_loan("Z", "X", owner_x)
    y_intact = w2.owner_stage.get(owner_y) == "Y" and w2.loan_counts["Z"] == {"Y": 1}
    snap_post_alias = w2.snapshot()

    record(
        "Owner isolation (alias & foreign claim)",
        "REJECT both; 0 moves",
        f"alias={msg_alias.split(':')[0]}; foreign={msg_foreign.split(':')[0]}",
        (not ok_alias) and (not ok_foreign) and snap_pre_alias == snap_post_alias,
    )
    record(
        "Owner isolation (close X preserves Y)",
        "Y hold intact (count=1)",
        f"y_intact={y_intact}; loans={w2.loan_counts.get('Z')}",
        y_intact,
    )

    # --- 3. Atomic refusal (1 hold and 2 holds) ---
    w3 = ProtocolWorld()
    z3_root = w3.live.seed()
    z3 = w3.build_2_over_6_stage("Z", seed_vertex=z3_root)
    ox, oy = 9101, 9102
    # One outstanding hold (X)
    w3.acquire_loan("Z", "X", ox)
    snap_1 = w3.snapshot()
    ok_u1, msg_u1 = _capture_exc(lambda: w3.unwind_stage(z3))
    unchanged_1 = w3.snapshot() == snap_1
    # Two outstanding holds (X and Y)
    w3.acquire_loan("Z", "Y", oy)
    snap_2 = w3.snapshot()
    ok_u2, msg_u2 = _capture_exc(lambda: w3.unwind_stage(z3))
    unchanged_2 = w3.snapshot() == snap_2
    # Release both -> clean unwind succeeds
    w3.release_loan("Z", "X", ox)
    w3.release_loan("Z", "Y", oy)
    ok_u0, msg_u0 = _capture_exc(lambda: w3.unwind_stage(z3))

    record(
        "Atomic refusal (1 outstanding hold: X)",
        "REJECT EarlyUnwindError; 0 moves; state+log unchanged",
        f"{msg_u1.split(':')[0]}; unchanged={unchanged_1}",
        (not ok_u1) and msg_u1.startswith("ProtocolEarlyUnwindError:") and unchanged_1,
    )
    record(
        "Atomic refusal (2 outstanding holds: X, Y)",
        "REJECT EarlyUnwindError; 0 moves; state+log unchanged",
        f"{msg_u2.split(':')[0]}; unchanged={unchanged_2}",
        (not ok_u2) and msg_u2.startswith("ProtocolEarlyUnwindError:") and unchanged_2,
    )
    record(
        "Atomic refusal (clean unwind after both released)",
        "PASS; stage handle retired",
        f"ok={ok_u0}; retained_count={len(w3.retained_receipts.get('Z', []))}",
        ok_u0 and "Z" not in w3.issued_handles and len(w3.retained_receipts.get("Z", [])) > 0,
    )

    # --- 4. Retention after return_fan ---
    w4 = ProtocolWorld()
    s_root = w4.live.seed()
    a, b = w4.split_double(s_root, stage_id="S_STAGE")
    # Build an unrelated second fan on fresh vertex and bond it to an external owner
    ext_parent = w4.live.seed()
    e1, e2 = w4.live.split(ext_parent, 2)
    ext_owner = w4.live.seed()
    w4.live.install_bond(ext_owner, {e1, e2})

    # Return the stage-tagged fan D(s_root) -> {a, b}
    ret_ok = w4.return_stage_fan("S_STAGE", s_root, {a, b})
    frozen_deleted_parent = s_root not in w4.live.fans
    ext_fan_alive = ext_parent in w4.live.fans and w4.live.bonds.get(ext_owner) is not None
    retained = w4.retained_receipts.get("S_STAGE", [])
    stage_retained = (
        len(retained) == 1
        and retained[0].parent == s_root
        and retained[0].exits == frozenset({a, b})
        and retained[0].op == "R"
    )

    # Compare with an ordinary untagged return on a separate world
    w_ord = ProtocolWorld()
    ord_root = w_ord.live.seed()
    oa, ob = w_ord.split_double(ord_root, stage_id=None)
    ord_ok = w_ord.return_stage_fan(None, ord_root, {oa, ob})
    ord_empty_archive = len(w_ord.retained_receipts) == 0

    record(
        "Retention after return_fan (live external ref preserved)",
        "frozen drops parent 0; external fan+bond survive",
        f"ret_ok={ret_ok}; deleted_0={frozen_deleted_parent}; ext_alive={ext_fan_alive}",
        ret_ok and frozen_deleted_parent and ext_fan_alive,
    )
    record(
        "Retention after return_fan (stage archive vs ordinary)",
        "stage receipt retained; ordinary archive empty",
        f"stage_retained={stage_retained}; ord_empty={ord_empty_archive}",
        ord_ok and stage_retained and ord_empty_archive,
    )

    return rows


def main() -> int:
    pre = verify_locked_hashes()
    rows = run_all_checks()
    post = verify_locked_hashes()
    assert pre == post, "Locked file hash changed during execution"

    all_ok = all(ok for _, _, _, ok in rows)
    print(f"Extension: {EXTENSION_TAG}")
    print(f"Checks: {sum(1 for _, _, _, ok in rows if ok)}/{len(rows)} passed")
    print()
    print("| Test Case | Expected | Observed | Result |")
    print("|---|---|---|---|")
    for case, expected, observed, ok in rows:
        print(f"| {case} | {expected} | {observed} | {'PASS' if ok else 'FAIL'} |")
    print()
    print("Read-only SHA-256 verification (pre == post):")
    for name, digest in post.items():
        print(f"  {digest}  {name}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
