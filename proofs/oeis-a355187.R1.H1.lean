import OMAReductions.R_oeis_a355187_R1
import Mathlib

/-!
# Proof of `oeis-a355187.R1.H1`

Proves that the integer discrepancy bounds `(k + 1) * |16 * a(n) - 15 * 10^n| < 16 * 10^n`
imply `a(n) / 10^n → 15 / 16` as `n → ∞`.
-/

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  intro hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hbound k
  refine ⟨N, fun n hn => ?_⟩
  have hInt := hN n hn
  have hReal :
      ((k : ℝ) + 1) * |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| <
        16 * (10 : ℝ) ^ n := by
    have hcast :
        (((k : ℤ) + 1 : ℤ) : ℝ) *
          (|16 * (((OMA.S_oeis_a355187.a n : ℕ) : ℤ)) - 15 * (((10 ^ n : ℕ) : ℤ))| : ℝ) <
          ((16 * (((10 ^ n : ℕ) : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hInt
    simpa [Int.cast_abs] using hcast
  have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have h16 : (0 : ℝ) < 16 * (10 : ℝ) ^ n := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist_eq :
      dist ((OMA.S_oeis_a355187.a n : ℝ) / (10 : ℝ) ^ n) (15 / 16) =
        |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| / (16 * (10 : ℝ) ^ n) := by
    rw [Real.dist_eq]
    have hsub :
        (OMA.S_oeis_a355187.a n : ℝ) / (10 : ℝ) ^ n - 15 / 16 =
          (16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n) / (16 * (10 : ℝ) ^ n) := by
      field_simp [h10.ne']
    rw [hsub, abs_div, abs_of_pos h16]
  rw [hdist_eq]
  have hdiv_lt :
      |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| / (16 * (10 : ℝ) ^ n) <
        1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ h16 hk1]
    linarith
  exact hdiv_lt.trans hk
