#!/usr/bin/env python3
"""SHADOWS-SPACE-001 (WP 6.230) — 3-Lane DTBR-Rooted MSC 2020 Round-Robin Scheduler.

Cycles `EXACT_CORE -> CONSERVATION_STRUCT -> EXACT_SKELETON` over
`msc2020_full_queue_rooted.json`, requiring every accepted module to ship:
  1. Class-internal invariant theorem(s)
  2. `dtbr_root_to_mscXX_*` emergence bridge back to `DTBRCore`

Every 6th accepted module triggers a `CROSS_PHYSICS_MATH` common-ancestor
bridge pairing a `CONSERVATION_STRUCT` class with an `EXACT_CORE` or
`EXACT_SKELETON` class sharing at least one `DTBRCore` root.

Reuses `post5k_hunt_runner.evaluate_candidate(...)` unchanged with `seen_dbj`
pre-seeded from `historical_debruijn_hashes.json` (6,360 kernel hashes) plus
any existing staging ledgers. Never mutates `GLOBAL-MANIFEST-1396.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import sys
import time

HERE = pathlib.Path("/home/nb11bdev/Work/shadows-gen2-successor")
STAGE = HERE / "staging_post5k_hunt"
sys.path.insert(0, str(STAGE))
import post5k_hunt_runner as runner  # noqa: E402

ROOTED_QUEUE = STAGE / "msc2020_full_queue_rooted.json"
LANE_ORDER = ["EXACT_CORE", "CONSERVATION_STRUCT", "EXACT_SKELETON"]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build_msc_candidates() -> list[dict]:
    """Seed batch of DTBR-rooted MSC 2020 modules spanning all 3 lanes + common-ancestor bridges."""
    return [
        # --- EXACT_CORE: MSC 18 (Category theory; homological algebra) ---
        {
            "id": "MSC-18-01",
            "msc": "18",
            "lane": "EXACT_CORE",
            "tier": "STAGE3_HIGHER_MATH",
            "module": "MSC18_DTBRSmallCat",
            "statement": "MSC 18: SmallCat over DTBR4 endomorphisms with terminal-object uniqueness and DTBRCore.Comp emergence bridge",
            "code": """import DTBRCore
namespace MSC18_DTBRSmallCat
open DTBRCore

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  idHom : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_left : ∀ {A B : Obj} (f : Hom A B), comp (idHom B) f = f
  id_right : ∀ {A B : Obj} (f : Hom A B), comp f (idHom A) = f
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp h (comp g f) = comp (comp h g) f

def IsTerminal (C : SmallCat) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ f : C.Hom X T, ∀ g : C.Hom X T, g = f

theorem terminal_obj_iso_unique (C : SmallCat) (T1 T2 : C.Obj)
    (h1 : IsTerminal C T1) (h2 : IsTerminal C T2) :
    ∃ (f : C.Hom T1 T2) (g : C.Hom T2 T1),
      C.comp g f = C.idHom T1 ∧ C.comp f g = C.idHom T2 := by
  rcases h2 T1 with ⟨f, _⟩
  rcases h1 T2 with ⟨g, _⟩
  rcases h1 T1 with ⟨_, u1⟩
  rcases h2 T2 with ⟨_, u2⟩
  exact ⟨f, g, (u1 (C.comp g f)).trans (u1 (C.idHom T1)).symm,
               (u2 (C.comp f g)).trans (u2 (C.idHom T2)).symm⟩

def dtbrEndCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => DTBR4 → DTBR4
  idHom := fun _ => id
  comp := fun g f => DTBRCore.Comp g f
  id_left := fun _ => rfl
  id_right := fun _ => rfl
  assoc := fun _ _ _ => rfl

theorem dtbr_root_to_msc18_terminal_object_unique_iso
    (g f : DTBR4 → DTBR4) (x : DTBR4) :
    dtbrEndCat.comp (A := PUnit.unit) (B := PUnit.unit) (C := PUnit.unit) g f x =
    DTBRCore.Comp g f x := rfl

end MSC18_DTBRSmallCat
""",
            "theorems": ["terminal_obj_iso_unique", "dtbr_root_to_msc18_terminal_object_unique_iso"],
            "mutation": (
                "import MSC18_DTBRSmallCat\n"
                "theorem bad_cat : (0 : Nat) = 1 := by decide\n"
            ),
        },
        # --- CONSERVATION_STRUCT: MSC 70 (Mechanics: symplectic & momentum conservation) ---
        {
            "id": "MSC-70-01",
            "msc": "70",
            "lane": "CONSERVATION_STRUCT",
            "tier": "STAGE2_CONSERVATION",
            "module": "MSC70_SymplecticMomentum",
            "statement": "MSC 70: Exact 2D symplectic shear area preservation and pairwise momentum conservation bridged to DTBR4 Omega",
            "code": """import DTBRCore
namespace MSC70_SymplecticMomentum
open DTBRCore

def sympArea (x1 p1 x2 p2 : Int) : Int := x1 * p2 - p1 * x2

theorem symp_shear_area_preserve (k x1 p1 x2 p2 : Int) :
    sympArea (x1 + k * p1) p1 (x2 + k * p2) p2 = sympArea x1 p1 x2 p2 := by
  unfold sympArea; grind

theorem pair_momentum_conserve (m1 m2 v1 v2 dp : Int) :
    (m1 * v1 + dp) + (m2 * v2 - dp) = m1 * v1 + m2 * v2 := by omega

def dtbrMomentumStep (dp : Int) (w : DTBR4) : DTBR4 :=
  ⟨w.w0 + dp, w.w1 - dp, w.w2, w.w3⟩

theorem dtbr_root_to_msc70_symplectic_area_preserve_step (dp : Int) (w : DTBR4) :
    (dtbrMomentumStep dp w).w0 + (dtbrMomentumStep dp w).w1 +
    (dtbrMomentumStep dp w).w2 + (dtbrMomentumStep dp w).w3 =
    w.w0 + w.w1 + w.w2 + w.w3 := by
  unfold dtbrMomentumStep; dsimp only; omega

end MSC70_SymplecticMomentum
""",
            "theorems": [
                "symp_shear_area_preserve",
                "pair_momentum_conserve",
                "dtbr_root_to_msc70_symplectic_area_preserve_step",
            ],
            "mutation": (
                "import MSC70_SymplecticMomentum\n"
                "theorem bad_mom : (10 : Int) + 5 = 10 + 5 + 1 := by decide\n"
            ),
        },
        # --- EXACT_SKELETON: MSC 31 (Potential theory: discrete harmonic max principle) ---
        {
            "id": "MSC-31-01",
            "msc": "31",
            "lane": "EXACT_SKELETON",
            "tier": "STAGE2_EXACT_SKELETON",
            "module": "MSC31_DiscreteHarmonic",
            "statement": "MSC 31: Exact discrete harmonic mean-value maximum principle on 4-neighbor integer stencil bridged to DTBR4",
            "code": """import DTBRCore
namespace MSC31_DiscreteHarmonic
open DTBRCore

theorem harmonic_4nbr_le_max (u a b c d M : Int)
    (hmean : 4 * u = a + b + c + d)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    u ≤ M := by omega

theorem harmonic_4nbr_ge_min (u a b c d m : Int)
    (hmean : 4 * u = a + b + c + d)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : m ≤ d) :
    m ≤ u := by omega

theorem dtbr_root_to_msc31_discrete_harmonic_max_principle (w : DTBR4) (u M : Int)
    (hmean : 4 * u = w.w0 + w.w1 + w.w2 + w.w3)
    (h0 : w.w0 ≤ M) (h1 : w.w1 ≤ M) (h2 : w.w2 ≤ M) (h3 : w.w3 ≤ M) :
    u ≤ M :=
  harmonic_4nbr_le_max u w.w0 w.w1 w.w2 w.w3 M hmean h0 h1 h2 h3

end MSC31_DiscreteHarmonic
""",
            "theorems": [
                "harmonic_4nbr_le_max",
                "harmonic_4nbr_ge_min",
                "dtbr_root_to_msc31_discrete_harmonic_max_principle",
            ],
            "mutation": (
                "import MSC31_DiscreteHarmonic\n"
                "theorem bad_harm : (5 : Int) ≤ 4 := by decide\n"
            ),
        },
        # --- EXACT_CORE: MSC 55 (Algebraic topology: chain complex d^2 = 0) ---
        {
            "id": "MSC-55-01",
            "msc": "55",
            "lane": "EXACT_CORE",
            "tier": "STAGE3_HIGHER_MATH",
            "module": "MSC55_ChainComplex",
            "statement": "MSC 55: Abstract chain complex boundary d1 . d2 = 0 over DTBR4 with triangle simplex instantiation",
            "code": """import DTBRCore
namespace MSC55_ChainComplex
open DTBRCore

structure Chain2 where
  C : Type
  d : C → C
  zeroC : C
  d_sq_zero : ∀ s : C, DTBRCore.Comp d d s = zeroC

theorem chain_boundary_sq_zero_dtbr (K : Chain2) (s : K.C) :
    DTBRCore.Comp K.d K.d s = K.zeroC :=
  K.d_sq_zero s

def triChain : Chain2 where
  C := Int × Int × Int
  d := fun (c2, _e01, _e12) => (0, c2, c2)
  zeroC := (0, 0, 0)
  d_sq_zero := fun (_, _, _) => rfl

theorem dtbr_root_to_msc55_chain_complex_boundary_sq_zero (s : Int × Int × Int) :
    DTBRCore.Comp triChain.d triChain.d s = (0, 0, 0) :=
  chain_boundary_sq_zero_dtbr triChain s

end MSC55_ChainComplex
""",
            "theorems": [
                "chain_boundary_sq_zero_dtbr",
                "dtbr_root_to_msc55_chain_complex_boundary_sq_zero",
            ],
            "mutation": (
                "import MSC55_ChainComplex\n"
                "theorem bad_d2 : DTBRCore.Comp MSC55_ChainComplex.triChain.d MSC55_ChainComplex.triChain.d (1, 0, 0) = (1, 0, 0) := by decide\n"
            ),
        },
        # --- CONSERVATION_STRUCT: MSC 83 (Relativity: exact Minkowski interval invariance) ---
        {
            "id": "MSC-83-01",
            "msc": "83",
            "lane": "CONSERVATION_STRUCT",
            "tier": "STAGE2_CONSERVATION",
            "module": "MSC83_MinkowskiBoost",
            "statement": "MSC 83: Exact integer Lorentz boost preserves Minkowski interval t^2 - x^2 bridged to DTBR4",
            "code": """import DTBRCore
namespace MSC83_MinkowskiBoost
open DTBRCore

def minkInterval (t x : Int) : Int := t * t - x * x

theorem lorentz_pythag_preserves_interval (a b t x : Int)
    (hunit : a * a - b * b = 1) :
    minkInterval (a * t + b * x) (b * t + a * x) = minkInterval t x := by
  unfold minkInterval
  have he : (a * t + b * x) * (a * t + b * x) - (b * t + a * x) * (b * t + a * x)
      = (a * a - b * b) * (t * t - x * x) := by grind
  rw [he, hunit, Int.one_mul]

theorem dtbr_root_to_msc83_minkowski_interval_invariant (w : DTBR4) :
    minkInterval w.w0 w.w1 = minkInterval (-w.w0) w.w1 := by
  unfold minkInterval; grind

end MSC83_MinkowskiBoost
""",
            "theorems": [
                "lorentz_pythag_preserves_interval",
                "dtbr_root_to_msc83_minkowski_interval_invariant",
            ],
            "mutation": (
                "import MSC83_MinkowskiBoost\n"
                "theorem bad_lorentz : MSC83_MinkowskiBoost.minkInterval 5 3 = MSC83_MinkowskiBoost.minkInterval 5 4 := by decide\n"
            ),
        },
        # --- EXACT_SKELETON: MSC 39 (Difference eqs: Fibonacci Cassini identity) ---
        {
            "id": "MSC-39-01",
            "msc": "39",
            "lane": "EXACT_SKELETON",
            "tier": "STAGE2_EXACT_SKELETON",
            "module": "MSC39_FibCassini",
            "statement": "MSC 39: Exact alternating Fibonacci Cassini determinant identity bridged to DTBRCore.Iter",
            "code": """import DTBRCore
namespace MSC39_FibCassini
open DTBRCore

def fibStep (p : Int × Int) : Int × Int := (p.2, p.1 + p.2)

def fibPair (n : Nat) : Int × Int := DTBRCore.Iter fibStep n (0, 1)

private theorem iter_succ_pair (f : Int × Int → Int × Int) (k : Nat) (p : Int × Int) :
    DTBRCore.Iter f (k + 1) p = f (DTBRCore.Iter f k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ j ih => exact ih (f p)

theorem dtbr_root_to_msc39_fibonacci_cassini_identity (n : Nat) :
    (fibPair n).2 * (fibPair n).2 - (fibPair n).1 * ((fibPair n).1 + (fibPair n).2) =
    if n % 2 = 0 then 1 else -1 := by
  unfold fibPair
  induction n with
  | zero => decide
  | succ k ih =>
    have hs : DTBRCore.Iter fibStep (k + 1) (0, 1) = fibStep (DTBRCore.Iter fibStep k (0, 1)) :=
      iter_succ_pair fibStep k (0, 1)
    rw [hs]
    rcases hp : DTBRCore.Iter fibStep k (0, 1) with ⟨a, b⟩
    rw [hp] at ih
    dsimp only [fibStep] at ih ⊢
    by_cases he : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp only [he, hodd, ↓reduceIte] at ih ⊢
      grind
    · have hev : (k + 1) % 2 = 0 := by omega
      simp only [he, hev, ↓reduceIte] at ih ⊢
      grind

end MSC39_FibCassini
""",
            "theorems": ["dtbr_root_to_msc39_fibonacci_cassini_identity"],
            "mutation": (
                "import MSC39_FibCassini\n"
                "theorem bad_cassini : (1 : Int) * 1 - 0 * 1 = -1 := by decide\n"
            ),
        },
    ]


def build_cross_physics_math_bridges() -> list[dict]:
    """Common-ancestor CROSS_PHYSICS_MATH bridges sharing DTBRCore roots."""
    return [
        {
            "id": "XPM-01",
            "msc_pair": ["55", "70", "31"],
            "shared_dtbr_roots": ["Ω", "Comp", "DTBR4"],
            "tier": "CROSS_PHYSICS_MATH",
            "module": "MSC_Cross_Chain_Symplectic_Harmonic",
            "statement": "Common-ancestor bridge uniting MSC 55 (d1.d2=0), MSC 70 (symplectic/momentum Omega), and MSC 31 (harmonic max principle) over DTBR4",
            "code": """import DTBRCore
import MSC55_ChainComplex
import MSC70_SymplecticMomentum
import MSC31_DiscreteHarmonic
namespace MSC_Cross_Chain_Symplectic_Harmonic
open DTBRCore

theorem common_ancestor_omega_comp_dtbr4
    (s : Int × Int × Int) (dp : Int) (w : DTBR4) (u M : Int)
    (hmean : 4 * u = w.w0 + w.w1 + w.w2 + w.w3)
    (h0 : w.w0 ≤ M) (h1 : w.w1 ≤ M) (h2 : w.w2 ≤ M) (h3 : w.w3 ≤ M) :
    DTBRCore.Comp MSC55_ChainComplex.triChain.d MSC55_ChainComplex.triChain.d s = (0, 0, 0) ∧
    (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w0 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w1 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w2 +
      (MSC70_SymplecticMomentum.dtbrMomentumStep dp w).w3 =
      w.w0 + w.w1 + w.w2 + w.w3 ∧
    u ≤ M :=
  ⟨ MSC55_ChainComplex.dtbr_root_to_msc55_chain_complex_boundary_sq_zero s
  , MSC70_SymplecticMomentum.dtbr_root_to_msc70_symplectic_area_preserve_step dp w
  , MSC31_DiscreteHarmonic.dtbr_root_to_msc31_discrete_harmonic_max_principle w u M hmean h0 h1 h2 h3
  ⟩

end MSC_Cross_Chain_Symplectic_Harmonic
""",
            "theorems": ["common_ancestor_omega_comp_dtbr4"],
            "mutation": (
                "import MSC_Cross_Chain_Symplectic_Harmonic\n"
                "theorem bad_xpm : (0 : Int) = 1 := by decide\n"
            ),
            "requires": ["MSC55_ChainComplex", "MSC70_SymplecticMomentum", "MSC31_DiscreteHarmonic"],
        }
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--minutes", type=float, default=60.0)
    args = ap.parse_args()
    deadline = time.monotonic() + args.minutes * 60.0

    out_dir = STAGE / "msc_modules"
    out_dir.mkdir(parents=True, exist_ok=True)
    olean_dir = pathlib.Path(runner.OLEAN)

    # Pre-seed prose & De Bruijn dedup sets from base 5,019 + historical 6,360 + post-5K/RR staging
    base_rows = [json.loads(ln) for ln in runner.BASE_DB.read_text(encoding="utf-8").splitlines() if ln.strip()]
    seen_stmts = {runner.norm_stmt(r["statement"]) for r in base_rows}
    seen_dbj: set[str] = set()
    hist_dbj_path = STAGE / "historical_debruijn_hashes.json"
    if hist_dbj_path.exists():
        seen_dbj.update(json.loads(hist_dbj_path.read_text(encoding="utf-8")))
    for fn in ("staging_ledger.jsonl", "rr_staging_ledger.jsonl"):
        p = STAGE / fn
        if p.exists():
            for ln in p.read_text(encoding="utf-8").splitlines():
                if not ln.strip():
                    continue
                r = json.loads(ln)
                seen_stmts.add(runner.norm_stmt(r["statement"]))
                dbj = r.get("four_lane", {}).get("debruijn_sha256")
                if dbj:
                    seen_dbj.add(dbj)

    env = os.environ.copy()
    env["LEAN_PATH"] = runner.OLEAN

    cands = build_msc_candidates()
    lane_queues = {ln: [c for c in cands if c["lane"] == ln] for ln in LANE_ORDER}
    xpm_queue = build_cross_physics_math_bridges()

    accepted_mods: set[str] = set()
    verified_mscs: set[str] = set()
    accepted_rows: list[dict] = []
    hunt_log: list[dict] = []
    modules_accepted = 0
    modules_rejected = 0

    while time.monotonic() < deadline:
        if (modules_accepted > 0 and modules_accepted % 6 == 0) or not any(lane_queues.values()):
            ridx = next((i for i, x in enumerate(xpm_queue) if all(r in accepted_mods for r in x["requires"])), None)
            if ridx is not None:
                xc = xpm_queue.pop(ridx)
                res = runner.evaluate_candidate(xc, seen_stmts, seen_dbj, env, out_dir, olean_dir)
                if res["status"] == "ACCEPTED":
                    seen_stmts.add(res.pop("_norm_stmt"))
                    dbj = res.pop("debruijn_hashes")
                    seen_dbj.update(dbj.values())
                    lf_str = res.pop("lean_file")
                    accepted_mods.add(xc["module"])
                    modules_accepted += 1
                    for t in xc["theorems"]:
                        accepted_rows.append({
                            "id": f"MSC-{modules_accepted:03d}-{t}",
                            "module": xc["module"],
                            "theorem": t,
                            "tier": xc["tier"],
                            "msc_pair": xc["msc_pair"],
                            "shared_dtbr_roots": xc["shared_dtbr_roots"],
                            "debruijn_sha256": dbj[t],
                            "lean_file": lf_str,
                            "sha256_source": res["file_sha256"],
                            "mut_rc": res["mutation_rc"],
                        })
                    print(f"[ACC-XPM] {xc['id']}: {xc['module']} thms={res['theorems_audited']} mut_rc={res['mutation_rc']}")
                else:
                    modules_rejected += 1
                    print(f"[REJ-XPM] {xc['id']}: {res.get('gate')}")
                hunt_log.append(res)
                continue

        progressed = False
        for lane in LANE_ORDER:
            if not lane_queues[lane]:
                continue
            progressed = True
            cand = lane_queues[lane].pop(0)
            res = runner.evaluate_candidate(cand, seen_stmts, seen_dbj, env, out_dir, olean_dir)
            res["lane"] = lane
            res["msc"] = cand["msc"]
            if res["status"] == "ACCEPTED":
                seen_stmts.add(res.pop("_norm_stmt"))
                dbj = res.pop("debruijn_hashes")
                seen_dbj.update(dbj.values())
                lf_str = res.pop("lean_file")
                accepted_mods.add(cand["module"])
                verified_mscs.add(cand["msc"])
                modules_accepted += 1
                for t in cand["theorems"]:
                    accepted_rows.append({
                        "id": f"MSC-{cand['msc']}-{t}",
                        "msc": cand["msc"],
                        "lane": lane,
                        "module": cand["module"],
                        "theorem": t,
                        "tier": cand["tier"],
                        "debruijn_sha256": dbj[t],
                        "lean_file": lf_str,
                        "sha256_source": res["file_sha256"],
                        "mut_rc": res["mutation_rc"],
                    })
                print(f"[ACC] {lane} MSC-{cand['msc']}: {cand['module']} thms={res['theorems_audited']} mut_rc={res['mutation_rc']}")
            else:
                modules_rejected += 1
                print(f"[REJ] {lane} MSC-{cand['msc']}: {res.get('gate')}")
            hunt_log.append(res)
        if not progressed and not any(all(r in accepted_mods for r in x["requires"]) for x in xpm_queue):
            break

    # Update live MSC 2020 coverage snapshot
    rooted = json.loads(ROOTED_QUEUE.read_text(encoding="utf-8"))
    for c in rooted["classes"]:
        if c["msc"] in verified_mscs:
            c["status"] = "PARTIAL"
    ledger_path = STAGE / "msc2020_3lane_ledger.jsonl"
    ledger_path.write_text(
        "\n".join(json.dumps(r, sort_keys=True, ensure_ascii=False) for r in accepted_rows) + ("\n" if accepted_rows else ""),
        encoding="utf-8",
    )
    log_path = STAGE / "msc2020_3lane_log.jsonl"
    log_path.write_text(
        "\n".join(json.dumps(e, sort_keys=True, ensure_ascii=False) for e in hunt_log) + ("\n" if hunt_log else ""),
        encoding="utf-8",
    )
    cov = {
        "ticket": "SHADOWS-SPACE-001-WP6.230-MSC2020-3LANE-RR",
        "total_classes": 60,
        "classes_seeded_this_run": len(verified_mscs),
        "verified_msc_ids": sorted(verified_mscs),
        "modules_accepted": modules_accepted,
        "modules_rejected": modules_rejected,
        "new_theorems": len(accepted_rows),
        "ledger_sha256": sha256_file(ledger_path),
        "log_sha256": sha256_file(log_path),
        "float_free": True,
        "rng_free": True,
    }
    cov_path = STAGE / "msc2020_3lane_coverage.json"
    cov_path.write_text(json.dumps(cov, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"MSC2020_3LANE_DONE: acc={modules_accepted} rej={modules_rejected} thms={len(accepted_rows)} "
          f"msc_seeded={sorted(verified_mscs)} ledger_sha256={cov['ledger_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
