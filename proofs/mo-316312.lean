import OMAStatements.S_mo_316312

-- Problem mo-316312
-- Credit: @tarnhold

/-! Chernoff upper bound on the lower tail of a weighted binomial sum. -/

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα0 hα1
  dsimp only
  set t : ℝ := min 1 (α / (w * (1 - α)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hα0 (mul_pos (by linarith) (by linarith)))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hpow_pos : 0 < t ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  rw [le_div_iff₀ hpow_pos, Finset.sum_mul]
  calc
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i * t ^ (α * (n : ℝ))
      ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ α * n),
          (n.choose i : ℝ) * w ^ i * t ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : (i : ℝ) ≤ α * (n : ℝ) := (Finset.mem_filter.mp hi).2
        have htr : t ^ (α * (n : ℝ)) ≤ t ^ (i : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hile
        rw [Real.rpow_natCast] at htr
        exact mul_le_mul_of_nonneg_left htr (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * w ^ i * t ^ i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro i _ _
        positivity
    _ = ∑ i ∈ Finset.range (n + 1), (w * t) ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, one_pow, mul_one]
        ring
    _ = (w * t + 1) ^ n := (add_pow (w * t) 1 n).symm
    _ = (1 + w * t) ^ n := by rw [add_comm]
