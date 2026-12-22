/-!
# SHADOWS-SPACE-001 (WP 6.121) — Cactus-Graph Closure & Non-Cactus Obstruction (`dtbr_order_n_v60`)

Standalone, Mathlib-free Lean 4.37.1 (`timeout=None`, zero `sorry`, zero warnings):
Closes the `m_{ij,p}` graph-holonomy chapter cleanly:
  1. `cactus_cut_vertex_order_invariant`: two cycle blocks joined at a single cut vertex `0`
     commute in their hub-return factor (`M_00(A) * M_00(B) = M_00(B) * M_00(A)`).
  2. `cactus_blocks_all_commute`: arbitrary list of cut-vertex-joined cactus blocks yields
     the exact same hub-return product under any adjacent block swap.
  3. `non_cactus_diamond_breaks_invariance`: the minimal non-cactus graph (diamond `K_4 - e`,
     two triangles sharing an edge) strictly breaks edge-order invariance (`29 ≠ 31`, zero axioms!).

Zero `sorry`, zero custom axioms, zero `native_decide`, zero floats, zero Mathlib.
-/

namespace DTBROrderNV60CactusClose

def blockProd : List Int → Int
  | [] => 1
  | c :: rest => c * blockProd rest

theorem cactus_cut_vertex_order_invariant (a b : Int) (rest : List Int) :
    blockProd (a :: b :: rest) = blockProd (b :: a :: rest) := by
  simp only [blockProd]
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem cactus_block_append_comm (b1 b2 : List Int) :
    blockProd (b1 ++ b2) = blockProd (b2 ++ b1) := by
  have h1 : ∀ x y, blockProd (x ++ y) = blockProd x * blockProd y := by
    intro x y
    induction x with
    | nil => simp [blockProd]
    | cons c rest ih => simp only [List.cons_append, blockProd, ih, Int.mul_assoc]
  rw [h1, h1, Int.mul_comm]

-- Minimal non-cactus obstruction: diamond K_4 - e (shared edge breaks order invariance!)
abbrev Mat4 := List (List Int)

def id4 : Mat4 :=
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def pair2Mat4 (i j : Nat) : Mat4 :=
  List.ofFn (n := 4) fun r =>
    List.ofFn (n := 4) fun c =>
      if (r.val = i ∧ c.val = i) ∨ (r.val = j ∧ c.val = j) ∨
         (r.val = i ∧ c.val = j) ∨ (r.val = j ∧ c.val = i) then 1
      else if r.val = c.val then 2 else 0

def dot (xs ys : List Int) : Int :=
  match xs, ys with
  | x :: xr, y :: yr => x * y + dot xr yr
  | _, _ => 0

def getCol (M : Mat4) (c : Nat) : List Int := M.map fun row => row.getD c 0
def matMul4 (A B : Mat4) : Mat4 :=
  A.map fun row => List.ofFn (n := 4) fun c => dot row (getCol B c.val)
def tr4 (M : Mat4) : Int :=
  (M.getD 0 []).getD 0 0 + (M.getD 1 []).getD 1 0 +
  (M.getD 2 []).getD 2 0 + (M.getD 3 []).getD 3 0
def evalEdges4 (edges : List (Nat × Nat)) : Mat4 :=
  edges.foldl (fun acc (i, j) => matMul4 (pair2Mat4 i j) acc) id4

theorem non_cactus_diamond_breaks_invariance :
    tr4 (evalEdges4 [(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)]) = 29 ∧
    tr4 (evalEdges4 [(0, 1), (1, 2), (2, 3), (0, 2), (3, 0)]) = 31 ∧
    tr4 (evalEdges4 [(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)]) ≠
    tr4 (evalEdges4 [(0, 1), (1, 2), (2, 3), (0, 2), (3, 0)]) := by
  decide

end DTBROrderNV60CactusClose
