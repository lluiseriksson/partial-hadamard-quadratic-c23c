import PartialHadamardC23c.PeakParity

namespace PartialHadamardC23c

/-- Sylvester `H₄` matrix. -/
def H4 : List (List Int) :=
  [ [1,  1,  1,  1],
    [1, -1,  1, -1],
    [1,  1, -1, -1],
    [1, -1, -1,  1] ]

/-- Column-flipped Sylvester `H₄` (cols 0, 2, 3 negated: breaks row-1 = all-1s). -/
def H4Flipped : List (List Int) :=
  [ [-1,  1, -1, -1],
    [-1, -1, -1,  1],
    [-1,  1,  1,  1],
    [-1, -1,  1, -1] ]

/-- Sylvester `H₈` (first 5 rows, cols 0, 1, 4 negated). -/
def H8Sub5Flipped : List (List Int) :=
  [ [-1, -1,  1,  1, -1,  1,  1,  1],
    [-1,  1,  1, -1, -1, -1,  1, -1],
    [-1, -1, -1, -1, -1,  1, -1, -1],
    [-1,  1, -1,  1, -1, -1, -1,  1],
    [-1, -1,  1,  1,  1, -1, -1, -1] ]

/-- Boolean checker for partial Hadamard orthogonality of width `4t`. -/
def checkOrtho (rows : List (List Int)) (N : Nat) : Bool :=
  rows.all (fun r => r.length == N && r.all (fun x => x == 1 || x == -1)) &&
  (List.range rows.length).all fun i =>
    (List.range rows.length).all fun j =>
      let r1 := rows.getD i []
      let r2 := rows.getD j []
      dotRow r1 r2 == (if i == j then (N : Int) else 0)

theorem H4_ortho : checkOrtho H4 4 = true := by decide
theorem H4Flipped_ortho : checkOrtho H4Flipped 4 = true := by decide
theorem H8Sub5Flipped_ortho : checkOrtho H8Sub5Flipped 8 = true := by decide

/-- Sylvester `H₄` extra dual-lattice peak at `θ = (π/4, π/4, π/4, π/4)`:
    `H₄ᵀ (1,1,1,1) = (4, 0, 0, 0) ∈ 4ℤ⁴`. -/
def colSums4 (rows : List (List Int)) : List Int :=
  (List.range 4).map fun c =>
    (rows.map fun r => r.getD c 0).foldl (· + ·) 0

theorem H4_extra_peak_witness : colSums4 H4 = [4, 0, 0, 0] := by decide

/-- Exact Gram-quartic trace `∑_{c,c'} r_{c,c'}^2` and `∑ r_{c,c'}^4` on `H₄` (`m=4, t=1`)
    and `H₄[:3]` (`m=3, t=1`). -/
def gramPowSum (rows : List (List Int)) (N p : Nat) : Int :=
  let cols := (List.range N).map fun c => rows.map fun r => r.getD c 0
  (cols.map fun v1 =>
    (cols.map fun v2 => (dotRow v1 v2) ^ p).foldl (· + ·) 0
  ).foldl (· + ·) 0

theorem H4_gram_trace_and_quartic :
    gramPowSum H4 4 2 = 64 ∧ gramPowSum H4 4 4 = 1024 := by decide

theorem H4_top3_gram_trace_and_quartic :
    gramPowSum (H4.take 3) 4 2 = 48 ∧ gramPowSum (H4.take 3) 4 4 = 336 := by decide

/-- Depth-`N` binary tree counter of `y ∈ {±1}^N` orthogonal to all rows (recursion depth `N`). -/
def H4Rep2 : List (List Int) := H4.map fun r => r ++ r

def countOrthTree (rows : List (List Int)) : Nat → List Int → Nat
  | 0, acc => if rows.all (fun r => dotRow r acc == 0) then 1 else 0
  | n + 1, acc => countOrthTree rows n (1 :: acc) + countOrthTree rows n (-1 :: acc)

/-- Exhaustive kernel-`decide` verification of `p₅(H₄^{(H₄, 2)}) = 16/256` (`K = 2`). -/
theorem H4Rep2_exact_extensions : countOrthTree H4Rep2 8 [] = 16 := by decide

end PartialHadamardC23c
