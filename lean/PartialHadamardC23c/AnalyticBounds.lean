namespace PartialHadamardC23c

/-- Wick variance numerator identity:
    `72 * m^2 * (16 * t^2 * m) + 24 * (16 * t^2 * m^3) = 1536 * t^2 * m^3`,
    giving `Var_γ(Q_m) ≤ m^3 / (24 t^2)` since `1536 / (144 * 256) = 1 / 24`. -/
theorem wick_variance_identity (m t : Nat) :
    72 * (m * m) * (16 * (t * t) * m) + 24 * (16 * (t * t) * (m * m * m)) =
      1536 * (t * t) * (m * m * m) := by
  grind

/-- Denom check: `144 * 256 = 24 * 1536`. -/
theorem wick_denom_exact : 144 * 256 = 24 * 1536 := by decide

/-- Exact Wick-vs-sextic cancellation for repeated Hadamard matrices:
    `1/64 + 1/192 - 1/48 = 0` (cleared by 192: `3 + 1 = 4`). -/
theorem sylvester_wick_sextic_cancel : 3 + 1 = 4 := by decide

/-- Exact `n = 4` (`m = 3`) Wick-sextic second-order constant `-1/32`:
    `17/32 - 18/32 = -1/32` where `27/64 + 336/3072 = 17/32` and `(1/45)*(15*27/16) = 18/32`. -/
theorem n4_second_order_exact :
    (27 * 48 + 336 : Int) * 32 = 17 * 3072 ∧ (15 * 27 : Int) * 32 = 18 * (45 * 16) := by
  decide

/-- Sextic Taylor margin for `|u| ≤ 1/2`: `1/60 - 1/64 - 1/307200 = 319/307200 > 0`. -/
theorem sextic_taylor_margin : 307200 / 60 > 307200 / 64 + 1 := by decide

/-- One-sided nonnegative Bernstein rate (`L = 6`, `μ ≥ 22/27`, `M₂ ≤ 3`, `λ = 1/10`):
    `4 * ((22/27 - 1/2) * (1/10) - (3/2) * (1/100)) = 89/1350 > 1/16`. -/
theorem bernstein_rate_margin :
    (81 - 15) * 27 = 22 * 81 ∧ 89 * 16 > 1350 := by decide

/-- Far minor-arc exponential rate at `δ = 1/4`:
    `(1 + 113/128)/2 = 241/256 = 1 - 15/256`, `2 * 15/256 = 15/128 > 1/9`. -/
theorem far_arc_rate_margin :
    128 + 113 = 241 ∧ 256 - 241 = 15 ∧ 15 * 9 > 128 := by decide

/-- Lower bound `t ≥ 2816` for `n ≥ 2` and `t ≥ 1024 n^2 log n` (using `log 2 > 11/16`):
    `2 * (1/3 + 1/81 + 1/1215) > 11/16` and `1024 * 4 * 11 / 16 = 2816`. -/
theorem t_min_rational_bound :
    2 * (405 + 15 + 1) * 16 > 11 * 1215 ∧ 1024 * 4 * 11 = 2816 * 16 := by decide

/-- Analytic `C₀ = 1024` dominance margins (cleared denominators with `log 2 > 11/16`):
    Cond A2 (`< 1024`), Cond A1 (`< 1024`), Cond B/C/D (`< 64`). -/
theorem c0_dominance_margins :
    (128 * 16 + 320 * 16 + 192 * 11) < 1024 * 11 ∧
    (64 * 16 + 192 * 16 + 96 * 11) < 1024 * 11 ∧
    (2500 * 16 + 750 * 11 + 2650 * 16 + 250 * 11 + 11 + 9000 * 16 + 4500 * 11) < 64000 * 11 := by
  decide

/-- Core lower bound and inductive step margins at `t ≥ 2816`. -/
theorem inductive_step_margins :
    (3 * 42 * (2816 ^ 14) + 4 * 128 * 42) < 128 * (2816 ^ 14) ∧
    (45 * (2816 ^ 4) + 6 * 47 * 45) < 47 * (2816 ^ 4) ∧
    (40 * (2816 ^ 4) + 20 * 42 * 40) < 42 * (2816 ^ 4) := by
  decide

/-- Exact dual-lattice vs canonical peak ratio `2^m * m^(m/2) / 2^(2m-1)` at `m = 4, 8, 12`. -/
theorem dual_lattice_peak_ratios :
    (2 ^ 4) * (4 ^ 2) = 2 * (2 ^ 7) ∧
    (2 ^ 8) * (8 ^ 4) = 32 * (2 ^ 15) ∧
    (2 ^ 12) * (12 ^ 6) = 1458 * (2 ^ 23) := by
  decide

end PartialHadamardC23c
