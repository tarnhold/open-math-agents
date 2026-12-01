import OMAReductions.R_oeis_a300984_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a300984.R1.H2.R1.H1`

Certifies the `B = 10 ^ 9` majority bound `(G (10 ^ 9)).card < 2 * ((G (10 ^ 9)).filter isA082539).card`
by bounding `(G (10 ^ 9)).card ≤ 406` and exhibiting `204` certified primes in `(G (10 ^ 9)).filter isA082539`.
-/

open Finset OMA.S_oeis_a300984

private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

private lemma smallPrimes_ge_two : ∀ d ∈ smallPrimes, 2 ≤ d := by decide

set_option maxRecDepth 4096 in
private lemma smallPrimes_complete_dec :
    ∀ m : Fin 423, 2 ≤ m.val →
      tinyPrimes.all (fun d => decide (m.val = d ∨ m.val % d ≠ 0)) = true →
      m.val ∈ smallPrimes := by
  decide

private lemma tinyPrimes_ge_two : ∀ d ∈ tinyPrimes, 2 ≤ d := by decide

private lemma mem_smallPrimes_of_prime {m : ℕ} (hm : m.Prime) (hlt : m < 423) :
    m ∈ smallPrimes := by
  apply smallPrimes_complete_dec ⟨m, hlt⟩ hm.two_le
  rw [List.all_eq_true]
  intro d hd
  rw [decide_eq_true_eq]
  by_cases hdiv : m % d = 0
  · have hd2 : 2 ≤ d := tinyPrimes_ge_two d hd
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hdiv
    exact Or.inl (((Nat.dvd_prime hm).mp hdvd).resolve_left (by omega)).symm
  · exact Or.inr hdiv

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 423 * 423) &&
    smallPrimes.all (fun d => decide (n = d ∨ n % d ≠ 0))

private lemma isPrimeB_iff {n : ℕ} (hn : n < 423 * 423) :
    isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hn2, _⟩, hall⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 423 := by nlinarith
    have hmem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime hmf_p hmf_lt
    have hdec := hall n.minFac hmem
    rw [decide_eq_true_eq] at hdec
    rcases hdec with heq | hmod
    · exact hnp (heq ▸ hmf_p)
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    refine ⟨⟨hp.two_le, hn⟩, ?_⟩
    intro d hd
    rw [decide_eq_true_eq]
    by_cases hmod : n % d = 0
    · have hd2 : 2 ≤ d := smallPrimes_ge_two d hd
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      exact Or.inl (((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)).symm
    · exact Or.inr hmod

private lemma prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  have hlt : n < 423 * 423 := by
    unfold isPrimeB at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  exact (isPrimeB_iff hlt).mp h

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedLt (b :: rest)

private lemma isSortedLt_gt {a : ℕ} {qs : List ℕ} (h : isSortedLt (a :: qs) = true) :
    ∀ x ∈ qs, a < x := by
  induction qs generalizing a with
  | nil => intro x hx; simp at hx
  | cons b rest ih =>
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hx)

private lemma nodup_of_isSortedLt : ∀ {l : List ℕ}, isSortedLt l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hgt := isSortedLt_gt h
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hmem => (lt_irrefl a (hgt a hmem)), nodup_of_isSortedLt h.2⟩

private lemma coprime_prod_of_gt {q : ℕ} {qs : List ℕ} (hq : q.Prime)
    (hgt : ∀ r ∈ qs, q < r) (hpr : ∀ r ∈ qs, r.Prime) : q.Coprime qs.prod := by
  induction qs with
  | nil => simp
  | cons r rest ih =>
    simp only [List.prod_cons]
    have hqr_lt : q < r := hgt r List.mem_cons_self
    have hr_p : r.Prime := hpr r List.mem_cons_self
    have hndvd : ¬ q ∣ r := by
      intro hd
      have heq := ((Nat.dvd_prime hr_p).mp hd).resolve_left hq.ne_one
      omega
    exact (hq.coprime_iff_not_dvd.mpr hndvd).mul_right
      (ih (fun x hx => hgt x (List.mem_cons_of_mem r hx))
          (fun x hx => hpr x (List.mem_cons_of_mem r hx)))

private lemma squarefree_prod_of_sorted {qs : List ℕ}
    (hsort : isSortedLt qs = true) (hpr : ∀ q ∈ qs, q.Prime) : Squarefree qs.prod := by
  induction qs with
  | nil => exact squarefree_one
  | cons q rest ih =>
    simp only [List.prod_cons]
    have hq : q.Prime := hpr q List.mem_cons_self
    have hgt : ∀ r ∈ rest, q < r := isSortedLt_gt hsort
    have hpr_rest : ∀ r ∈ rest, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem q hr)
    have htail_sort : isSortedLt rest = true := by
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [isSortedLt, Bool.and_eq_true] at hsort
        exact hsort.2
    have hcop : q.Coprime rest.prod := coprime_prod_of_gt hq hgt hpr_rest
    exact (Nat.squarefree_mul hcop).mpr
      ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime q).mpr hq), ih htail_sort hpr_rest⟩

private def isSqfreeCert (V : ℕ) (qs : List ℕ) : Bool :=
  isSortedLt qs && qs.all isPrimeB && decide (qs.prod = V)

private lemma squarefree_of_cert {V : ℕ} {qs : List ℕ} (h : isSqfreeCert V qs = true) :
    Squarefree V := by
  unfold isSqfreeCert at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← h.2]
  exact squarefree_prod_of_sorted h.1.1 (fun q hq => prime_of_isPrimeB (h.1.2 q hq))

private def checkA082539 (p : ℕ) : Bool :=
  isPrimeB p && decide (p + 1 < 126 * 126) &&
    (List.range 126).all (fun d =>
      decide (d ≤ 1 ∨ p + 1 ≤ d ∨ (p + 1) % d ≠ 0) ||
        (!isPrimeB (d - 1) && !isPrimeB ((p + 1) / d - 1)))

private lemma isA082539_of_check {p : ℕ} (h : checkA082539 p = true) : isA082539 p := by
  unfold checkA082539 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hp : p.Prime := prime_of_isPrimeB h.1.1
  have hp_lt : p + 1 < 126 * 126 := h.1.2
  refine ⟨hp, ?_⟩
  intro q hq hqp hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra! hk1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  have hq_lt_bound : q < 423 * 423 := by omega
  have hq_b : isPrimeB q = true := (isPrimeB_iff hq_lt_bound).mpr hq
  by_cases hsmall : q + 1 < 126
  · have hd := h.2 (q + 1) (List.mem_range.mpr hsmall)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at hd
    rcases hd with (hle | hge | hmod) | ⟨hf1, _⟩
    · have := hq.two_le; omega
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd ⟨k, hk⟩)
    · simp [hq_b] at hf1
  · have hk_lt : k < 126 := by
      by_contra! hk_ge
      have hmul_ge : 126 * 126 ≤ (q + 1) * k := Nat.mul_le_mul (by omega) hk_ge
      omega
    have hd := h.2 k (List.mem_range.mpr hk_lt)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at hd
    rcases hd with (hle | hge | hmod) | ⟨_, hf2⟩
    · omega
    · have h2le : 2 * k ≤ (q + 1) * k :=
        Nat.mul_le_mul_right k (by have := hq.two_le; omega)
      omega
    · exact hmod (Nat.mod_eq_zero_of_dvd ⟨q + 1, by linarith⟩)
    · have hmul : k * (q + 1) = p + 1 := by linarith
      have hdiv : (p + 1) / k = q + 1 := by
        rw [← hmul, Nat.mul_div_right _ (by omega)]
      rw [hdiv] at hf2
      simp [hq_b] at hf2

private def geomSum (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => geomSum b n + b ^ (n + 1)

private lemma geomSum_eq (b n : ℕ) : geomSum b n = ∑ a ∈ range (n + 1), b ^ a := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

private def certs : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) := [
  (13, 6, 2, [2, 3, 7], [3, 11, 19, 37]),
  (37, 2, 2, [2, 3, 19], [3, 5, 11, 59]),
  (61, 2, 3, [2, 3, 31], [2, 31, 109, 239]),
  (73, 5, 3, [2, 3, 37], [2, 3, 19, 37, 43, 137]),
  (109, 8, 3, [2, 3, 5, 11], [2, 5, 11, 83, 191, 383]),
  (157, 6, 2, [2, 3, 79], [3, 5, 11, 17, 1123]),
  (193, 7, 3, [2, 3, 97], [2, 3, 23, 29, 47, 97, 101]),
  (229, 2, 2, [2, 3, 5, 23], [3, 241, 509]),
  (277, 6, 2, [2, 3, 139], [3, 5, 11, 13, 47, 97]),
  (313, 2, 2, [2, 3, 157], [3, 29, 53, 149]),
  (373, 4, 2, [2, 3, 11, 17], [3, 23, 62659]),
  (397, 5, 2, [2, 3, 199], [3, 101, 107, 307]),
  (409, 6, 2, [2, 3, 5, 41], [3, 11, 61, 71, 149]),
  (421, 7, 2, [2, 3, 211], [3, 103, 271, 541]),
  (457, 5, 2, [2, 3, 229], [3, 61, 109, 661]),
  (541, 2, 3, [2, 3, 271], [2, 23, 271, 281, 317]),
  (613, 4, 2, [2, 3, 307], [3, 13, 89, 3361]),
  (661, 2, 2, [2, 3, 331], [3, 5, 29, 31, 227]),
  (673, 2, 2, [2, 3, 337], [3, 827, 1279]),
  (709, 4, 2, [2, 3, 5, 71], [3, 17, 197, 1553]),
  (733, 9, 2, [2, 3, 367], [3, 83, 1427, 1549]),
  (757, 4, 2, [2, 3, 379], [3, 229, 25889]),
  (829, 6, 2, [2, 3, 5, 83], [3, 5387, 5407]),
  (877, 2, 2, [2, 3, 439], [3, 5, 11, 103, 317]),
  (997, 3, 2, [2, 3, 499], [3, 1741, 2857]),
  (1009, 4, 2, [2, 3, 5, 101], [3, 13, 367, 2207]),
  (1033, 9, 2, [2, 3, 11, 47], [3, 11, 103, 563, 571]),
  (1069, 3, 2, [2, 3, 5, 107], [3, 5, 709, 1613]),
  (1093, 4, 2, [2, 3, 547], [3, 1601, 7717]),
  (1117, 2, 2, [2, 3, 13, 43], [3, 5, 439, 1327]),
  (1129, 5, 2, [2, 3, 5, 113], [3, 887, 30203]),
  (1153, 4, 2, [2, 3, 577], [3, 23, 41, 61, 239]),
  (1201, 4, 2, [2, 3, 601], [3, 23, 181, 3583]),
  (1213, 6, 2, [2, 3, 607], [3, 11, 13, 17, 25643]),
  (1237, 3, 2, [2, 3, 619], [3, 17, 29, 53, 293]),
  (1297, 5, 2, [2, 3, 11, 59], [3, 67, 503, 1049]),
  (1321, 3, 2, [2, 3, 661], [3, 113, 77261]),
  (1381, 4, 2, [2, 3, 691], [3, 163, 337, 359]),
  (1453, 2, 2, [2, 3, 727], [3, 59, 101, 827]),
  (1489, 2, 2, [2, 3, 5, 149], [3, 11, 107, 4397]),
  (1597, 2, 2, [2, 3, 17, 47], [3, 5, 31, 193, 199]),
  (1621, 6, 2, [2, 3, 811], [3, 5, 17, 89, 14713]),
  (1657, 3, 2, [2, 3, 829], [3, 13, 41, 73, 353]),
  (1669, 7, 2, [2, 3, 5, 167], [3, 5, 41, 619, 1867]),
  (1741, 4, 2, [2, 3, 13, 67], [3, 29, 419, 2579]),
  (1753, 4, 2, [2, 3, 877], [3, 23, 53, 67, 389]),
  (1789, 4, 2, [2, 3, 5, 179], [3, 13, 1069, 2381]),
  (1801, 2, 2, [2, 3, 17, 53], [3, 5, 11, 179, 769]),
  (1873, 6, 2, [2, 3, 937], [3, 11, 61, 229, 967]),
  (1933, 4, 2, [2, 3, 967], [3, 17, 41, 157, 353]),
  (1993, 7, 2, [2, 3, 997], [3, 41, 347, 23743]),
  (2017, 5, 2, [2, 3, 1009], [3, 127, 163, 4129]),
  (2137, 7, 2, [2, 3, 1069], [3, 283, 677, 2027]),
  (2161, 3, 2, [2, 3, 23, 47], [3, 29, 293, 2749]),
  (2221, 5, 2, [2, 3, 11, 101], [3, 41, 107, 23623]),
  (2269, 2, 2, [2, 3, 5, 227], [3, 101, 271, 439]),
  (2341, 2, 2, [2, 3, 1171], [3, 5, 31, 179, 461]),
  (2377, 4, 2, [2, 3, 29, 41], [3, 2819, 20719]),
  (2389, 2, 2, [2, 3, 5, 239], [3, 79, 103, 1637]),
  (2437, 2, 2, [2, 3, 23, 53], [3, 5, 607, 4567]),
  (2473, 4, 2, [2, 3, 1237], [3, 1907, 33151]),
  (2557, 3, 2, [2, 3, 1279], [3, 41, 53, 101, 149]),
  (2593, 3, 2, [2, 3, 1297], [3, 13, 677, 3821]),
  (2677, 4, 2, [2, 3, 13, 103], [3, 4153, 17837]),
  (2689, 4, 2, [2, 3, 5, 269], [3, 17, 43, 59, 1733]),
  (2713, 5, 2, [2, 3, 23, 59], [3, 41, 1483, 2543]),
  (2797, 2, 2, [2, 3, 1399], [3, 5, 1091, 3347]),
  (2833, 2, 2, [2, 3, 13, 109], [3, 3361, 5573]),
  (2857, 4, 2, [2, 3, 1429], [3, 23, 1567, 2341]),
  (2917, 4, 2, [2, 3, 1459], [3, 41, 59, 103, 353]),
  (3061, 4, 2, [2, 3, 1531], [3, 43, 61, 36923]),
  (3109, 4, 2, [2, 3, 5, 311], [3, 13, 67, 251, 457]),
  (3169, 4, 2, [2, 3, 5, 317], [3, 2543, 40819]),
  (3217, 5, 2, [2, 3, 1609], [3, 43, 607, 8329]),
  (3253, 3, 2, [2, 3, 1627], [3, 37, 389, 3677]),
  (3301, 2, 2, [2, 3, 13, 127], [3, 5, 223, 22807]),
  (3313, 5, 2, [2, 3, 1657], [3, 29, 1229, 6469]),
  (3433, 3, 2, [2, 3, 17, 101], [3, 13, 1621, 2797]),
  (3469, 2, 2, [2, 3, 5, 347], [3, 11, 269, 9491]),
  (3517, 3, 2, [2, 3, 1759], [3, 4889, 12653]),
  (3529, 6, 2, [2, 3, 5, 353], [3, 19, 2027, 13693]),
  (3637, 2, 2, [2, 3, 17, 107], [3, 5, 31, 79, 2521]),
  (3673, 3, 2, [2, 3, 11, 167], [3, 29, 313, 7433]),
  (3733, 2, 2, [2, 3, 1867], [3, 11, 919, 3217]),
  (3769, 6, 2, [2, 3, 5, 13, 29], [3, 97, 191, 32467]),
  (3853, 4, 2, [2, 3, 41, 47], [3, 193, 439, 1811]),
  (3889, 3, 2, [2, 3, 5, 389], [3, 5, 17, 197, 4517]),
  (4057, 3, 2, [2, 3, 2029], [3, 13, 113, 137, 409]),
  (4093, 5, 2, [2, 3, 23, 89], [3, 5527, 63667]),
  (4177, 2, 2, [2, 3, 2089], [3, 5, 11, 577, 1283]),
  (4201, 4, 2, [2, 3, 11, 191], [3, 13, 71, 83, 2381]),
  (4261, 3, 2, [2, 3, 2131], [3, 157, 541, 1069]),
  (4273, 3, 2, [2, 3, 2137], [3, 61, 433, 3457]),
  (4357, 4, 2, [2, 3, 2179], [3, 13, 911, 16567]),
  (4441, 2, 2, [2, 3, 2221], [3, 5, 11, 97, 8627]),
  (4621, 3, 2, [2, 3, 2311], [3, 13, 1801, 4561]),
  (4657, 4, 2, [2, 3, 17, 137], [3, 1607, 139483]),
  (4789, 4, 2, [2, 3, 5, 479], [3, 17, 23, 271, 2237]),
  (4813, 3, 2, [2, 3, 29, 83], [3, 2633, 43997]),
  (4909, 4, 2, [2, 3, 5, 491], [3, 13, 71, 149, 1811]),
  (4933, 2, 2, [2, 3, 2467], [3, 2003, 28351]),
  (4993, 3, 2, [2, 3, 11, 227], [3, 13, 89, 277, 389]),
  (5077, 3, 2, [2, 3, 2539], [3, 3833, 33629]),
  (5101, 3, 2, [2, 3, 2551], [3, 41, 53, 233, 257]),
  (5113, 3, 2, [2, 3, 2557], [3, 17, 797, 9649]),
  (5197, 2, 2, [2, 3, 23, 113], [3, 5, 1973, 6389]),
  (5209, 4, 2, [2, 3, 5, 521], [3, 131, 181, 11827]),
  (5233, 2, 2, [2, 3, 2617], [3, 11, 79, 151, 487]),
  (5413, 3, 2, [2, 3, 2707], [3, 29, 61, 113, 733]),
  (5437, 4, 2, [2, 3, 2719], [3, 29, 53, 197, 1009]),
  (5521, 4, 2, [2, 3, 11, 251], [3, 59, 67, 79693]),
  (5569, 4, 2, [2, 3, 5, 557], [3, 23, 29, 53, 9067]),
  (5581, 2, 2, [2, 3, 2791], [3, 5, 11, 173, 7639]),
  (5689, 2, 2, [2, 3, 5, 569], [3, 31, 83, 149, 197]),
  (5869, 4, 2, [2, 3, 5, 587], [3, 41, 2441, 3557]),
  (6037, 2, 2, [2, 3, 3019], [3, 5, 53, 487, 659]),
  (6073, 4, 2, [2, 3, 3037], [3, 13, 41, 53, 103, 131]),
  (6121, 4, 2, [2, 3, 3061], [3, 23, 251, 67073]),
  (6133, 4, 2, [2, 3, 3067], [3, 29, 907, 14779]),
  (6217, 2, 2, [2, 3, 3109], [3, 5, 701, 25733]),
  (6277, 4, 2, [2, 3, 43, 73], [3, 61, 593, 11257]),
  (6301, 4, 2, [2, 3, 23, 137], [3, 43, 157, 60779]),
  (6337, 3, 2, [2, 3, 3169], [3, 13, 17, 29, 31333]),
  (6361, 4, 2, [2, 3, 3181], [3, 17, 41, 379, 1583]),
  (6373, 2, 2, [2, 3, 3187], [3, 11, 29, 199, 1493]),
  (6469, 4, 2, [2, 3, 5, 647], [3, 13, 673, 49433]),
  (6553, 2, 2, [2, 3, 29, 113], [3, 11, 293, 31091]),
  (6577, 3, 2, [2, 3, 11, 13, 23], [3, 41, 1289, 4093]),
  (6637, 2, 2, [2, 3, 3319], [3, 5, 11, 53, 179, 197]),
  (6673, 2, 2, [2, 3, 47, 71], [3, 53, 73, 107, 251]),
  (6781, 4, 2, [2, 3, 3391], [3, 13, 131, 263, 1061]),
  (6997, 2, 2, [2, 3, 3499], [3, 5, 337, 67801]),
  (7213, 3, 2, [2, 3, 3607], [3, 1493, 174257]),
  (7297, 2, 2, [2, 3, 41, 89], [3, 5, 11, 937, 2411]),
  (7309, 3, 2, [2, 3, 5, 17, 43], [3, 5, 3041, 17569]),
  (7393, 3, 2, [2, 3, 3697], [3, 11489, 23789]),
  (7417, 2, 2, [2, 3, 3709], [3, 5, 29, 127, 6971]),
  (7477, 3, 2, [2, 3, 3739], [3, 41, 2309, 2953]),
  (7537, 2, 2, [2, 3, 3769], [3, 5, 131, 439, 461]),
  (8053, 3, 2, [2, 3, 4027], [3, 13, 41, 137, 4441]),
  (8089, 2, 2, [2, 3, 5, 809], [3, 11, 317, 43787]),
  (8101, 3, 2, [2, 3, 4051], [3, 113, 1093, 2657]),
  (8209, 3, 2, [2, 3, 5, 821], [3, 5, 13, 193, 26861]),
  (8221, 3, 2, [2, 3, 4111], [3, 17, 857, 23197]),
  (8233, 3, 2, [2, 3, 23, 179], [3, 53, 2293, 2789]),
  (8269, 2, 2, [2, 3, 5, 827], [3, 11, 1787, 8117]),
  (8293, 2, 2, [2, 3, 11, 13, 29], [3, 31, 103, 50261]),
  (8377, 3, 2, [2, 3, 59, 71], [3, 17, 181, 114041]),
  (8461, 3, 2, [2, 3, 4231], [3, 41, 1181, 7393]),
  (8521, 3, 2, [2, 3, 4261], [3, 13, 4073, 6857]),
  (8629, 2, 2, [2, 3, 5, 863], [3, 4177, 41597]),
  (8641, 2, 2, [2, 3, 29, 149], [3, 5, 5051, 6899]),
  (8677, 3, 2, [2, 3, 4339], [3, 13, 1601, 18089]),
  (8713, 3, 2, [2, 3, 4357], [3, 10321, 36781]),
  (8893, 3, 2, [2, 3, 4447], [3, 13, 29, 281, 3733]),
  (9013, 3, 2, [2, 3, 4507], [3, 4289, 94709]),
  (9109, 3, 2, [2, 3, 5, 911], [3, 5, 1009, 82241]),
  (9277, 2, 2, [2, 3, 4639], [3, 5, 11, 97, 37643]),
  (9601, 2, 2, [2, 3, 4801], [3, 5, 3851, 11171]),
  (9769, 2, 2, [2, 3, 5, 977], [3, 1301, 171169]),
  (9781, 3, 2, [2, 3, 67, 73], [3, 5209, 91837]),
  (9817, 2, 2, [2, 3, 4909], [3, 5, 53, 193, 4397]),
  (9973, 3, 2, [2, 3, 4987], [3, 97, 313, 16381]),
  (10141, 3, 2, [2, 3, 11, 461], [3, 13, 53, 673, 1109]),
  (10273, 3, 2, [2, 3, 11, 467], [3, 449, 941, 1249]),
  (10321, 3, 2, [2, 3, 13, 397], [3, 3001, 177493]),
  (10333, 3, 2, [2, 3, 5167], [3, 89, 421, 14249]),
  (10357, 3, 2, [2, 3, 5179], [3, 37, 601, 24121]),
  (10453, 2, 2, [2, 3, 5227], [3, 53, 1033, 4657]),
  (10501, 2, 2, [2, 3, 59, 89], [3, 5, 3203, 16067]),
  (10837, 3, 2, [2, 3, 5419], [3, 113, 761, 6829]),
  (10861, 2, 2, [2, 3, 5431], [3, 5, 11, 193, 25931]),
  (11113, 3, 2, [2, 3, 5557], [3, 109, 1997, 2837]),
  (11161, 3, 2, [2, 3, 5581], [3, 73, 197, 43313]),
  (11317, 2, 2, [2, 3, 5659], [3, 5, 557, 107309]),
  (11497, 2, 2, [2, 3, 5749], [3, 5, 5573, 11069]),
  (11677, 2, 2, [2, 3, 5839], [3, 5, 563, 113027]),
  (12289, 2, 2, [2, 3, 5, 1229], [3, 29, 317, 38333]),
  (12301, 2, 2, [2, 3, 6151], [3, 5, 4013, 17597]),
  (12517, 2, 2, [2, 3, 11, 569], [3, 5, 5881, 12433]),
  (12541, 2, 2, [2, 3, 6271], [3, 5, 179, 433, 947]),
  (12553, 2, 2, [2, 3, 6277], [3, 6823, 53891]),
  (12601, 2, 2, [2, 3, 6301], [3, 5, 3539, 20939]),
  (12637, 2, 2, [2, 3, 71, 89], [3, 5, 29, 467, 5503]),
  (12829, 2, 2, [2, 3, 5, 1283], [3, 149, 271, 9511]),
  (12841, 2, 2, [2, 3, 6421], [3, 5, 11, 29, 149, 1619]),
  (13093, 2, 2, [2, 3, 6547], [3, 107, 1109, 3371]),
  (13177, 2, 2, [2, 3, 11, 599], [3, 5, 101, 193, 4157]),
  (13513, 2, 2, [2, 3, 29, 233], [3, 103, 127, 32573]),
  (13669, 2, 2, [2, 3, 5, 1367], [3, 53, 1327, 6199]),
  (13693, 2, 2, [2, 3, 41, 167], [3, 17291, 25303]),
  (13729, 2, 2, [2, 3, 5, 1373], [3, 197, 491, 4547]),
  (14437, 2, 2, [2, 3, 7219], [3, 5, 173, 241, 2333]),
  (14593, 2, 2, [2, 3, 7297], [3, 14723, 33751]),
  (14737, 2, 2, [2, 3, 7369], [3, 5, 11, 751, 12269]),
  (15013, 2, 2, [2, 3, 7507], [3, 79, 83, 80209]),
  (15073, 2, 2, [2, 3, 7537], [3, 29, 1931, 9467]),
  (15241, 2, 2, [2, 3, 7621], [3, 5, 631, 171799]),
  (15277, 2, 2, [2, 3, 7639], [3, 5, 29, 271, 13859]),
  (15361, 2, 2, [2, 3, 7681], [3, 5, 31, 1777, 1999]),
  (15493, 2, 2, [2, 3, 61, 127], [3, 193, 1489, 1949]),
  (15601, 2, 2, [2, 3, 29, 269], [3, 5, 101, 967, 1163]),
  (15661, 2, 2, [2, 3, 41, 191], [3, 5, 11, 79, 107, 1231]),
  (15733, 2, 2, [2, 3, 7867], [3, 31, 1613, 11551])
]

private def checkOneCert (c : ℕ × ℕ × ℕ × List ℕ × List ℕ) : Bool :=
  let p := c.1
  let i := c.2.1
  let j := c.2.2.1
  let qs1 := c.2.2.2.1
  let qs2 := c.2.2.2.2
  decide (p < 15812 ∧ p % 12 = 1 ∧ 2 ≤ i ∧ 2 ≤ j ∧ 2 ^ i * p ^ j ≤ 10 ^ 9) &&
    checkA082539 p &&
    isSqfreeCert (3 * (1 + p)) qs1 &&
    isSqfreeCert (geomSum 2 i * geomSum p j - 3 * (1 + p)) qs2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma certs_valid :
    certs.all checkOneCert = true ∧
      isSortedLt (certs.map Prod.fst) = true ∧
      (certs.map Prod.fst).length = 204 := by
  decide

private def upperK : Finset ℕ :=
  (range 1318).filter fun k =>
    isPrimeB (12 * k + 1) &&
      ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun r => decide ((3 * (12 * k + 2)) % (r * r) ≠ 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma upperK_card : upperK.card = 406 := by
  decide

private lemma sqrt_quarter_billion : Nat.sqrt (10 ^ 9 / 4) = 15811 := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num))
  · exact Nat.le_sqrt.mpr (by norm_num)

theorem OMA.solution : OMA.R_oeis_a300984_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a300984_R1_H2_R1.H1
  dsimp only
  set G : Finset ℕ := (range (Nat.sqrt (10 ^ 9 / 4) + 1)).filter fun p => p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2 ^ i * p ^ j ≤ 10 ^ 9 ∧
    Squarefree (3 * (1 + p)) ∧
    Squarefree ((∑ a ∈ range (i + 1), 2 ^ a) * (∑ b ∈ range (j + 1), p ^ b) - 3 * (1 + p))
  have hsqrt : Nat.sqrt (10 ^ 9 / 4) + 1 = 15812 := by rw [sqrt_quarter_billion]
  have hG_upper : G.card ≤ 406 := by
    have hsub : G ⊆ upperK.image (fun k => 12 * k + 1) := by
      intro p hp
      simp only [G, mem_filter, mem_range, hsqrt] at hp
      obtain ⟨hp_lt, hp12, hp_pr, _, _, _, _, _, hsq1, _⟩ := hp
      refine mem_image.mpr ⟨p / 12, ?_, by omega⟩
      unfold upperK
      rw [mem_filter, mem_range, Bool.and_eq_true, List.all_eq_true]
      have hp_eq : 12 * (p / 12) + 1 = p := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [hp_eq]
        exact (isPrimeB_iff (by omega)).mpr hp_pr
      · intro r hr
        rw [decide_eq_true_eq]
        intro hmod
        have hr_ne1 : r ≠ 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          omega
        have hdvd : r * r ∣ 3 * (1 + p) := by
          have heq2 : 12 * (p / 12) + 2 = 1 + p := by omega
          rw [heq2] at hmod
          exact Nat.dvd_of_mod_eq_zero hmod
        exact hr_ne1 (Nat.isUnit_iff.mp (hsq1 r hdvd))
    calc
      G.card ≤ (upperK.image (fun k => 12 * k + 1)).card := card_le_card hsub
      _ ≤ upperK.card := card_image_le
      _ = 406 := upperK_card
  obtain ⟨hall, hsort, hlen⟩ := certs_valid
  rw [List.all_eq_true] at hall
  set ps : List ℕ := certs.map Prod.fst
  have hnodup : ps.Nodup := nodup_of_isSortedLt hsort
  have hps_card : ps.toFinset.card = 204 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hps_sub : ps.toFinset ⊆ G.filter isA082539 := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨c, hc_mem, rfl⟩ := hp
    have hc_ok := hall c hc_mem
    unfold checkOneCert at hc_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_ok
    obtain ⟨⟨⟨⟨hp_lt, hp12, hi2, hj2, hpow⟩, ha08⟩, hsq1⟩, hsq2⟩ := hc_ok
    have ha08_prop : isA082539 c.1 := isA082539_of_check ha08
    refine mem_filter.mpr ⟨?_, ha08_prop⟩
    simp only [G, mem_filter, mem_range, hsqrt]
    refine ⟨hp_lt, hp12, ha08_prop.1, c.2.1, c.2.2.1, hi2, hj2, hpow,
      squarefree_of_cert hsq1, ?_⟩
    rw [← geomSum_eq 2 c.2.1, ← geomSum_eq c.1 c.2.2.1]
    exact squarefree_of_cert hsq2
  have hG_lower : 204 ≤ (G.filter isA082539).card := by
    rw [← hps_card]
    exact card_le_card hps_sub
  omega
