namespace PartialHadamardC23c

/-- Sum of first `k` odd numbers: `∑_{m=1}^{k} (2m - 1)`. -/
def sumOdd : Nat → Nat
  | 0 => 0
  | k + 1 => sumOdd k + (2 * k + 1)

/-- Sum of squares: `∑_{m=0}^{k-1} m^2`. -/
def sumSq : Nat → Nat
  | 0 => 0
  | k + 1 => sumSq k + k * k

/-- Sum of cubes: `∑_{m=0}^{k-1} m^3`. -/
def sumCube : Nat → Nat
  | 0 => 0
  | k + 1 => sumCube k + k * k * k

theorem sumOdd_eq_sq (k : Nat) : sumOdd k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, ih, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem peak_exponent_telescopes (n : Nat) :
    sumOdd (n - 1) = (n - 1) * (n - 1) := by
  exact sumOdd_eq_sq (n - 1)

theorem sumSq_six_eq (n : Nat) :
    6 * sumSq n = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change 6 * (sumSq (m + 1) + (m + 1) * (m + 1)) =
        (m + 2) * (m + 1) * (2 * m + 3)
      rw [Nat.mul_add, ih]
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub1, hsub3]
      grind

theorem quartic_binom_decomp (n : Nat) (hn : 2 ≤ n) :
    n * (n - 1) * (2 * n - 1) = 2 * n * (n - 1) * (n - 2) + 3 * n * (n - 1) := by
  have h : 2 * n - 1 = 2 * (n - 2) + 3 := by omega
  rw [h]
  grind

theorem sumCube_four_eq (n : Nat) :
    4 * sumCube n = n * n * ((n - 1) * (n - 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change 4 * (sumCube (m + 1) + (m + 1) * (m + 1) * (m + 1)) =
        (m + 2) * (m + 2) * ((m + 1) * (m + 1))
      rw [Nat.mul_add, ih]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      grind

theorem step_exponent_diff (m : Nat) (hm : 1 ≤ m) :
    (m + 1) * m * (2 * m + 1) - m * (m - 1) * (2 * m - 1) = 6 * m * m := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h1, h2, h3]
    grind

theorem step_quartic_diff (m : Nat) (hm : 1 ≤ m) :
    (m + 1) * (m + 1) * (m * m) - m * m * ((m - 1) * (m - 1)) = 4 * m * m * m := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : k + 1 - 1 = k := by omega
    rw [h1]
    grind

end PartialHadamardC23c
