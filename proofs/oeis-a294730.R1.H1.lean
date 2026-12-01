import OMAReductions.R_oeis_a294730_R1
import Mathlib

/-!
# Proof of `oeis-a294730.R1.H1`

Proves that any positive multiple `m` of `6` whose number of divisors equals `2 * n`
for a prime `n` has the form `m = 3 * 2 ^ (n - 1)` or `m = 2 * 3 ^ (n - 1)`.
-/

private lemma tau_prime_pow {p e : ℕ} (hp : p.Prime) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_prime_pow_mul {p e r : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ r) :
    (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
  have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    tau_prime_pow hp]

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ∃ a r : ℕ, 0 < r ∧ ¬ p ∣ r ∧ m = p ^ a * r := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hp2 : 2 ≤ p := hp.two_le
      have hm'_pos : 0 < m' := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hm
      have hm'_lt : m' < p * m' := by nlinarith
      obtain ⟨a, r, hr_pos, hndvd, rfl⟩ := ih m' hm'_lt hm'_pos
      exact ⟨a + 1, r, hr_pos, hndvd, by ring⟩
    · exact ⟨0, m, hm, hpm, by simp⟩

private lemma card_divisors_pos_of_pos {k : ℕ} (hk : 0 < k) : 1 ≤ k.divisors.card := by
  have hmem : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
  exact Finset.card_pos.mpr ⟨1, hmem⟩

private lemma eq_one_of_card_divisors_eq_one {k : ℕ} (hk : 0 < k) (hc : k.divisors.card = 1) :
    k = 1 := by
  by_contra hne
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk.ne'⟩
  have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hk_mem
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hne)] at hle
  omega

private lemma factor_two_mul_prime {u v w n : ℕ} (hn : n.Prime)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 1 ≤ w) (hprod : u * v * w = 2 * n) :
    w = 1 ∧ ((u = 2 ∧ v = n) ∨ (u = n ∧ v = 2)) := by
  by_cases h2u : 2 ∣ u
  · obtain ⟨u1, rfl⟩ := h2u
    have hu1 : 1 ≤ u1 := by omega
    have hsub : u1 * (v * w) = n := by linarith
    have hvw_dvd : v * w ∣ n := ⟨u1, by linarith⟩
    have hvw_ge : 2 ≤ v * w := by nlinarith
    have hvw_eq : v * w = n := ((Nat.dvd_prime hn).mp hvw_dvd).resolve_left (by omega)
    have hu1_eq : u1 = 1 := by nlinarith
    have hv_dvd : v ∣ n := ⟨w, hvw_eq.symm⟩
    have hv_eq : v = n := ((Nat.dvd_prime hn).mp hv_dvd).resolve_left (by omega)
    have hw_eq : w = 1 := by nlinarith [hn.two_le]
    exact ⟨hw_eq, Or.inl ⟨by omega, hv_eq⟩⟩
  · have hcop : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2u).symm
    have hu_dvd2n : u ∣ 2 * n := ⟨v * w, by linarith⟩
    have hu_dvd_n : u ∣ n := hcop.dvd_of_dvd_mul_left hu_dvd2n
    have hu_eq : u = n := ((Nat.dvd_prime hn).mp hu_dvd_n).resolve_left (by omega)
    have hvw_eq : v * w = 2 := by nlinarith [hn.two_le]
    have hv_le : v ≤ 2 := by nlinarith
    have hv_eq : v = 2 := by omega
    have hw_eq : w = 1 := by nlinarith
    exact ⟨hw_eq, Or.inr ⟨hu_eq, hv_eq⟩⟩

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hcard
  obtain ⟨a, m1, hm1_pos, h2_m1, rfl⟩ := extract_prime_pow Nat.prime_two m hm
  have h2_dvd : 2 ∣ 2 ^ a * m1 := dvd_trans (by decide : 2 ∣ 6) h6
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    have haz : a = 0 := by omega
    subst haz
    simp at h2_dvd
    exact h2_m1 h2_dvd
  have h3_dvd_all : 3 ∣ 2 ^ a * m1 := dvd_trans (by decide : 3 ∣ 6) h6
  have hcop32 : (3 : ℕ).Coprime (2 ^ a) := (by decide : (3 : ℕ).Coprime 2).pow_right a
  have h3_m1 : 3 ∣ m1 := hcop32.dvd_of_dvd_mul_left h3_dvd_all
  obtain ⟨b, k, hk_pos, h3_k, rfl⟩ := extract_prime_pow Nat.prime_three m1 hm1_pos
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hbz : b = 0 := by omega
    subst hbz
    simp at h3_m1
    exact h3_k h3_m1
  have hcard1 : (2 ^ a * (3 ^ b * k)).divisors.card =
      (a + 1) * (b + 1) * k.divisors.card := by
    rw [card_divisors_prime_pow_mul Nat.prime_two h2_m1,
      card_divisors_prime_pow_mul Nat.prime_three h3_k, mul_assoc]
  rw [hcard1] at hcard
  obtain ⟨hw1, hcases⟩ := factor_two_mul_prime hn (by omega) (by omega)
    (card_divisors_pos_of_pos hk_pos) hcard
  have hk1 : k = 1 := eq_one_of_card_divisors_eq_one hk_pos hw1
  subst hk1
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · right
    have ha' : a = 1 := by omega
    have hb' : b = n - 1 := by omega
    subst ha' hb'
    ring
  · left
    have ha' : a = n - 1 := by omega
    have hb' : b = 1 := by omega
    subst ha' hb'
    ring
