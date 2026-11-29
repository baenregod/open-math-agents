import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Round the contribution of each odd prime p up to the next binary power,
and give 2 its exact weight. The exponent of the resulting product is
completely additive on positive integers. Each prime shift 1+p has
at least the rounded exponent of p. Applying this weight to the balance
bounds the total ratio of the rounded seed to the actual seed.
-/

namespace DyadicBudget

private def width (p : ℕ) : ℕ := if p = 2 then 1 else p.log2 + 1

private def bits (n : ℕ) : ℕ := (n.primeFactorsList.map width).sum

private theorem bits_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bits (m*n) = bits m + bits n := by
  simpa [bits] using ((Nat.perm_primeFactorsList_mul hm hn).map width).sum_eq

private theorem bits_prime {p : ℕ} (hp : p.Prime) : bits p = width p := by
  simp [bits, Nat.primeFactorsList_prime hp]

private theorem bits_pow_two (a : ℕ) : bits (2^a) = a := by
  induction a with
  | zero => simp [bits]
  | succ a ih => rw [pow_succ, bits_mul (by positivity) (by decide), ih, bits_prime Nat.prime_two]; simp [width]

private theorem factor_le_pow_width (p : ℕ) : p ≤ 2 ^ width p := by
  by_cases h : p = 2
  · subst p; decide
  · simp only [width, if_neg h, Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

private theorem le_pow_bits {n : ℕ} (hn : n ≠ 0) : n ≤ 2 ^ bits n := by
  have aux (L : List ℕ) : L.prod ≤ 2 ^ (L.map width).sum := by
    induction L with
    | nil => simp
    | cons p L ih =>
      simpa [pow_add] using Nat.mul_le_mul (factor_le_pow_width p) ih
  simpa only [Nat.prod_primeFactorsList hn, bits] using aux n.primeFactorsList

private theorem shift_increases {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    bits p ≤ bits (1+p) := by
  rw [bits_prime hp, width, if_neg h2, Nat.log2_eq_log_two]
  have h := le_pow_bits (n := 1+p) (by omega)
  exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp.ne_zero).2 (by omega)

private theorem bits_product (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ S, f p ≠ 0) :
    bits (∏ p ∈ S, f p) = ∑ p ∈ S, bits (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bits]
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => h q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      bits_mul (h p (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]

private theorem seed_bits {u a c : ℕ} {S : Finset ℕ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    bits u ≤ a + 1 + bits c := by
  have h0 : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have h1 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hs p hp).1.ne_zero
  have h := congrArg bits bal
  rw [bits_mul hu (Finset.prod_ne_zero_iff.mpr h0),
    bits_mul (by positivity) (Finset.prod_ne_zero_iff.mpr h1),
    bits_mul (by decide : 2 ≠ 0) (mul_ne_zero (by positivity) hc),
    bits_mul (by positivity) hc, bits_pow_two, bits_prime Nat.prime_two] at h
  change bits u + bits (∏ p ∈ S, (1+p)) = 1 + (a + bits c) + bits (∏ p ∈ S, p) at h
  rw [bits_product S (fun p => 1+p) h0, bits_product S (fun p => p) h1] at h
  have hle := Finset.sum_le_sum (s := S) (fun p hp => shift_increases (hs p hp).1 (hs p hp).2)
  change (∑ p ∈ S, bits p) ≤ ∑ p ∈ S, bits (1+p) at hle
  omega

private def ratio (n : ℕ) : ℚ := ((2 ^ bits n : ℕ) : ℚ) / (n : ℚ)

private theorem ratio_ge_one {n : ℕ} (hn : n ≠ 0) : 1 ≤ ratio n := by
  have hpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (le_div_iff₀ hpos).2
  simpa only [one_mul] using (show (n : ℚ) ≤ ((2 ^ bits n : ℕ) : ℚ) by exact_mod_cast le_pow_bits hn)

private theorem ratio_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ratio (m*n) = ratio m * ratio n := by
  simp only [ratio, bits_mul hm hn, pow_add, Nat.cast_mul, div_mul_div_comm]

private theorem ratio_mono_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) :
    ratio m ≤ ratio n := by
  obtain ⟨k, rfl⟩ := hd
  have hm := left_ne_zero_of_mul hn
  have hk := right_ne_zero_of_mul hn
  rw [ratio_mul hm hk]
  exact le_mul_of_one_le_right (by have := ratio_ge_one hm; linarith) (ratio_ge_one hk)

private theorem sum_le_ratio (T : Finset ℕ) (ht : ∀ p ∈ T, p ≠ 0) :
    (∑ p ∈ T, (ratio p - 1)) + 1 ≤ ratio (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [ratio, bits]
  | @insert p T hp ih =>
    have hp0 := ht p (Finset.mem_insert_self _ _)
    have ht0 : ∀ q ∈ T, q ≠ 0 := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    have hprod : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.sum_insert hp, Finset.prod_insert hp, ratio_mul hp0 hprod]
    have hcross := mul_nonneg (sub_nonneg.mpr (ratio_ge_one hp0))
      (sub_nonneg.mpr (ratio_ge_one hprod))
    linarith [ih ht0, hcross]

private theorem prime_product_dvd {n : ℕ} (T : Finset ℕ)
    (ht : ∀ q ∈ T, q.Prime ∧ q ∣ n) : (∏ q ∈ T, q) ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hprime := (ht p (Finset.mem_insert_self _ _)).1
    have htail : ∀ q ∈ T, q.Prime ∧ q ∣ n := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (ht p (Finset.mem_insert_self _ _)).2 (ih htail)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes hprime (htail q hq).1).mpr (fun e => hp (e.symm ▸ hq))

private theorem defects_of_seed {u a c : ℕ} {S T : Finset ℕ}
    (hc : c ≠ 0) (lower : 2^a ≤ u) (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ u)
    (bal : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    (∑ p ∈ T, (((2 ^ (p.log2+1) - p : ℕ) : ℚ) / (p : ℚ))) ≤ ((2 ^ (1+bits c) : ℕ) : ℚ) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < 2^a) lower
  have limit := seed_bits hu.ne' hc hs bal
  have powlimit : (2:ℕ)^bits u ≤ (2^(1+bits c))*u := calc
    (2:ℕ)^bits u ≤ 2^(a+1+bits c) := Nat.pow_le_pow_right (by decide) limit
    _ = 2^(1+bits c) * 2^a := by rw [show a+1+bits c = (1+bits c)+a by omega, pow_add]
    _ ≤ 2^(1+bits c) * u := Nat.mul_le_mul_left _ lower
  have hratio : ratio u ≤ ((2^(1+bits c) : ℕ) : ℚ) := by
    apply (div_le_iff₀ (show (0:ℚ) < u by exact_mod_cast hu)).2
    exact_mod_cast powlimit
  have hT := sum_le_ratio T (fun p hp => (ht p hp).1.ne_zero)
  have hdiv := prime_product_dvd T (fun p hp => ⟨(ht p hp).1, (ht p hp).2.2⟩)
  have hsum := hT.trans ((ratio_mono_dvd hu.ne' hdiv).trans hratio)
  have hterms (p : ℕ) (hp : p ∈ T) :
      (((2 ^ (p.log2+1) - p : ℕ) : ℚ) / (p : ℚ)) = ratio p - 1 := by
    obtain ⟨hpp, hp2, _⟩ := ht p hp
    have hn : p ≤ 2^(p.log2+1) := by simpa [width, hp2] using factor_le_pow_width p
    have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [Nat.cast_sub hn, sub_div, div_self hne, ratio, bits_prime hpp, width, if_neg hp2]
  rw [Finset.sum_congr rfl hterms]
  linarith

end DyadicBudget

open DyadicBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro c hc _
  refine ⟨2 ^ (1 + bits c), ?_⟩
  intro a S
  dsimp only
  intro ha _ _ _ hinc hpr bal
  let u := ∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p)
  let T := S.filter (fun p => p ∣ (2^a+1)/(2^(2^a.factorization 2)+1))
  have hσ : 2^a+1 ∣ u := by
    dsimp [u]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0 < a) hc]
    exact dvd_mul_right _ _
  have hu : 0 < u := Finset.prod_pos (fun p _ => by omega)
  have lower : 2^a ≤ u := by have := Nat.le_of_dvd hu hσ; omega
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := by
    have h := (Finset.mem_Icc.mp (hinc hp)).1
    exact ⟨(hpr p hp).1, by omega⟩
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ∣ u := by
    obtain ⟨hpS, hq⟩ := Finset.mem_filter.mp hp
    have hdiv := Nat.div_dvd_of_dvd (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.fermat_dvd_seed (a:=a) (by omega))
    exact ⟨(hs p hpS).1, (hs p hpS).2, hq.trans (hdiv.trans hσ)⟩
  exact defects_of_seed hc.pos.ne' lower hs ht bal
