namespace PartialHadamardC23c

/-- Every entry of `r` is `+1` or `-1`. -/
def IsSignRow (r : List Int) : Prop :=
  ∀ x ∈ r, x = 1 ∨ x = -1

/-- Sum of entries in a row. -/
def rowSum : List Int → Int
  | [] => 0
  | x :: xs => x + rowSum xs

/-- Inner product of two rows of equal length. -/
def dotRow : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, y :: ys => x * y + dotRow xs ys
  | _, _ => 0

/-- Number of `-1` entries in a row. -/
def negCount : List Int → Nat
  | [] => 0
  | x :: xs => (if x = -1 then 1 else 0) + negCount xs

/-- Number of coordinates where both rows equal `-1`. -/
def commonNeg : List Int → List Int → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x = -1 ∧ y = -1 then 1 else 0) + commonNeg xs ys
  | _, _ => 0

theorem rowSum_eq_len_sub_two_neg (r : List Int) (hr : IsSignRow r) :
    rowSum r = (r.length : Int) - 2 * (negCount r : Int) := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 1 ∨ x = -1 := hr x (List.Mem.head _)
    have hxs : IsSignRow xs := fun y hy => hr y (List.Mem.tail _ hy)
    have ih' := ih hxs
    rcases hx with rfl | rfl <;> simp [rowSum, negCount] <;> omega

theorem dotRow_eq_len_sub_neg (r1 r2 : List Int) (hlen : r1.length = r2.length)
    (h1 : IsSignRow r1) (h2 : IsSignRow r2) :
    dotRow r1 r2 =
      (r1.length : Int) - 2 * (negCount r1 : Int) - 2 * (negCount r2 : Int)
      + 4 * (commonNeg r1 r2 : Int) := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases r2 with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hx : x = 1 ∨ x = -1 := h1 x (List.Mem.head _)
      have hy : y = 1 ∨ y = -1 := h2 y (List.Mem.head _)
      have hxs : IsSignRow xs := fun z hz => h1 z (List.Mem.tail _ hz)
      have hys : IsSignRow ys := fun z hz => h2 z (List.Mem.tail _ hz)
      have ih' := ih ys hlen' hxs hys
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [dotRow, negCount, commonNeg] <;> omega

/-- Universal parity congruence: any two orthogonal `±1` rows of length `4t`
    have the SAME parity of `-1` entries. -/
theorem ortho_same_neg_parity (t : Nat) (r1 r2 : List Int)
    (hl1 : r1.length = 4 * t) (hl2 : r2.length = 4 * t)
    (h1 : IsSignRow r1) (h2 : IsSignRow r2) (horth : dotRow r1 r2 = 0) :
    negCount r1 % 2 = negCount r2 % 2 := by
  have hd := dotRow_eq_len_sub_neg r1 r2 (by omega) h1 h2
  omega

/-- Number of odd integer entries in a peak coordinate vector `ks`. -/
def oddCount : List Int → Nat
  | [] => 0
  | k :: ks => (if k % 2 ≠ 0 then 1 else 0) + oddCount ks

/-- Column dot product `∑_j k_j v_j` is ALWAYS even when `oddCount ks` is even
    and every `v_j ∈ {±1}` (so `M_c = (∑_j k_j v_{j,c}) / 2 ∈ Z`). -/
theorem col_peak_dot_even (ks v : List Int) (hlen : ks.length = v.length)
    (hv : IsSignRow v) (heven : oddCount ks % 2 = 0) :
    dotRow ks v % 2 = 0 := by
  suffices hmod : ∀ (ks v : List Int), ks.length = v.length → IsSignRow v →
      (dotRow ks v % 2 = 0 ↔ oddCount ks % 2 = 0) by
    exact (hmod ks v hlen hv).mpr heven
  intro ks'
  induction ks' with
  | nil =>
    intro v' hlen' _
    cases v' with
    | nil => simp [dotRow, oddCount]
    | cons _ _ => simp at hlen'
  | cons k kt ih =>
    intro v' hlen' hv'
    cases v' with
    | nil => simp at hlen'
    | cons x xs =>
      have hlen'' : kt.length = xs.length := by simpa using hlen'
      have hx : x = 1 ∨ x = -1 := hv' x (List.Mem.head _)
      have hxs : IsSignRow xs := fun y hy => hv' y (List.Mem.tail _ hy)
      have ih' := ih xs hlen'' hxs
      rcases hx with rfl | rfl <;> simp only [dotRow, oddCount] <;> split <;> omega

/-- Total doubled half-turn sum `∑_{j=1}^m k_j * (∑_{c=1}^{4t} v_{j,c})`. -/
def totalPeakDot : List Int → List (List Int) → Int
  | [], [] => 0
  | k :: ks, r :: rs => k * rowSum r + totalPeakDot ks rs
  | _, _ => 0

private theorem single_row_peak_mod4 (t q : Int) (k : Int) (pBit : Int)
    (hp : pBit = 0 ∨ pBit = 1) :
    (k * (4 * t - 2 * (2 * q + pBit)) - 2 * pBit * (if k % 2 ≠ 0 then (1 : Int) else 0)) % 4 = 0 := by
  have hk : k = 2 * (k / 2) + k % 2 := by omega
  split
  · have hk1 : k % 2 = 1 := by omega
    have hk' : k = 2 * (k / 2) + 1 := by omega
    rcases hp with rfl | rfl
    · have h : k * (4 * t - 2 * (2 * q + 0)) - 2 * 0 * 1 = 4 * (k * (t - q)) := by grind
      rw [h]; omega
    · have h : k * (4 * t - 2 * (2 * q + 1)) - 2 * 1 * 1 =
          4 * (k * (t - q) - (k / 2) - 1) := by grind
      rw [h]; omega
  · have hk' : k = 2 * (k / 2) := by omega
    have h : k * (4 * t - 2 * (2 * q + pBit)) - 2 * pBit * 0 =
        4 * ((k / 2) * (2 * t - (2 * q + pBit))) := by grind
    rw [h]; omega

/-- Helper: if every row in `rows` has length `4t`, is a sign row, and has `negCount % 2 = p`,
    then `totalPeakDot ks rows ≡ 2 * (p % 2) * oddCount ks (mod 4)`. -/
theorem totalPeakDot_mod4_aux (t p : Nat) (ks : List Int) (rows : List (List Int))
    (hlen : ks.length = rows.length)
    (hrows : ∀ r ∈ rows, r.length = 4 * t ∧ IsSignRow r ∧ negCount r % 2 = p % 2) :
    (totalPeakDot ks rows - 2 * ((p % 2 : Nat) : Int) * (oddCount ks : Int)) % 4 = 0 := by
  induction ks generalizing rows with
  | nil =>
    cases rows with
    | nil => simp [totalPeakDot, oddCount]
    | cons _ _ => simp at hlen
  | cons k kt ih =>
    cases rows with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : kt.length = rs.length := by simpa using hlen
      have hr := hrows r (List.Mem.head _)
      have hrs : ∀ r' ∈ rs, r'.length = 4 * t ∧ IsSignRow r' ∧ negCount r' % 2 = p % 2 :=
        fun r' hr' => hrows r' (List.Mem.tail _ hr')
      have ih' := ih rs hlen' hrs
      have hsum : rowSum r = 4 * (t : Int) - 2 * (negCount r : Int) := by
        have h := rowSum_eq_len_sub_two_neg r hr.2.1
        rw [hr.1] at h
        omega
      have hneg := hr.2.2
      have hnr : (negCount r : Int) = 2 * ((negCount r / 2 : Nat) : Int) + ((p % 2 : Nat) : Int) := by
        omega
      have hp : ((p % 2 : Nat) : Int) = 0 ∨ ((p % 2 : Nat) : Int) = 1 := by omega
      have hterm := single_row_peak_mod4 (t : Int) ((negCount r / 2 : Nat) : Int) k ((p % 2 : Nat) : Int) hp
      rw [← hnr] at hterm
      simp only [totalPeakDot, oddCount]
      rw [hsum]
      have hcast : (((if k % 2 ≠ 0 then 1 else 0) + oddCount kt : Nat) : Int) =
          (if k % 2 ≠ 0 then (1 : Int) else 0) + (oddCount kt : Int) := by
        split <;> omega
      rw [hcast]
      have hdiff :
          k * (4 * (t : Int) - 2 * (negCount r : Int)) + totalPeakDot kt rs -
            2 * ((p % 2 : Nat) : Int) * ((if k % 2 ≠ 0 then (1 : Int) else 0) + (oddCount kt : Int)) =
          (k * (4 * (t : Int) - 2 * (negCount r : Int)) -
            2 * ((p % 2 : Nat) : Int) * (if k % 2 ≠ 0 then (1 : Int) else 0)) +
          (totalPeakDot kt rs - 2 * ((p % 2 : Nat) : Int) * (oddCount kt : Int)) := by
        grind
      rw [hdiff]
      omega

/-- **Universal All-Peak `+1` Sign Theorem (Lemma 2):**
    For ANY partial Hadamard matrix `rows` of width `4t` (pairwise orthogonal `±1` rows)
    and ANY peak vector `ks` in `Λ_m` (`oddCount ks` even), `totalPeakDot ks rows` is
    divisible by `4`. Consequently, `∑_c M_c = totalPeakDot / 2` is EVEN and
    `∏_{c=1}^{4t} (-1)^{M_c} = +1`. -/
theorem all_peak_sign_plus_one (t : Nat) (ks : List Int) (rows : List (List Int))
    (hlen : ks.length = rows.length)
    (hwidth : ∀ r ∈ rows, r.length = 4 * t ∧ IsSignRow r)
    (horth : ∀ i j (hi : i < rows.length) (hj : j < rows.length),
      i ≠ j → dotRow rows[i] rows[j] = 0)
    (heven : oddCount ks % 2 = 0) :
    totalPeakDot ks rows % 4 = 0 := by
  cases rows with
  | nil =>
    cases ks with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons r0 rs =>
    have hr0 := hwidth r0 (List.Mem.head _)
    have hpar : ∀ r ∈ r0 :: rs, r.length = 4 * t ∧ IsSignRow r ∧ negCount r % 2 = negCount r0 % 2 := by
      intro r hr
      have hw := hwidth r hr
      refine ⟨hw.1, hw.2, ?_⟩
      rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx, rfl⟩
      by_cases h0 : idx = 0
      · subst h0; rfl
      · have hdot : dotRow (r0 :: rs)[idx] (r0 :: rs)[0] = 0 :=
          horth idx 0 hidx (Nat.zero_lt_succ _) h0
        exact ortho_same_neg_parity t (r0 :: rs)[idx] r0 hw.1 hr0.1 hw.2 hr0.2 hdot
    have haux := totalPeakDot_mod4_aux t (negCount r0) ks (r0 :: rs) hlen hpar
    have ho : (oddCount ks : Int) = 2 * ((oddCount ks / 2 : Nat) : Int) := by omega
    have h2 : (2 * ((negCount r0 % 2 : Nat) : Int) * (oddCount ks : Int)) % 4 = 0 := by
      rw [ho]
      have hmul : 2 * ((negCount r0 % 2 : Nat) : Int) * (2 * ((oddCount ks / 2 : Nat) : Int)) =
          4 * (((negCount r0 % 2 : Nat) : Int) * ((oddCount ks / 2 : Nat) : Int)) := by
        grind
      rw [hmul]
      omega
    omega

/-- **Structural Sharpness (Theorem 2, Odd-K Impossibility):**
    The sum of an ODD number of `±1` signs can NEVER vanish. Hence any `m × 4t`
    partial Hadamard matrix formed by repeating an invertible `m × m` Hadamard
    block an ODD number `K` of times has ZERO orthogonal `(m+1)`-th rows. -/
theorem odd_sign_sum_ne_zero (s : List Int) (hs : IsSignRow s) (hodd : s.length % 2 = 1) :
    rowSum s ≠ 0 := by
  have h := rowSum_eq_len_sub_two_neg s hs
  omega

end PartialHadamardC23c
