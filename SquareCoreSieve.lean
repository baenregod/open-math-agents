import Mathlib
open scoped BigOperators Nat

/-!
# A stopped prime-factor calculation for single repeated odd primes

Consider the balance of a unitary perfect number with binary exponent a > 0,
one repeated odd prime p of exponent e, and distinct simple odd primes S.
Normalize a prime q outside the prescribed stops by replacing it by q+1
and factoring recursively. A stop preserves the multiplicity of that prime.

The exact normalized balance supplies a core-only size obstruction.
Adding an auxiliary prime r to the stops gives a one-copy bound because
r occurs at most once in S. A collision forced by p^d+1 persists whenever
e/d is odd. For p congruent to 1 mod 3, the binary seed already consumes
the available 3, so even one visit to 3 from p^d+1 is too many.

The definitions and soundness theorems work at any cutoff. The reproducible
examples at the end cover the 316 odd primes below 2100. With e = 2 they
leave [3,5,11,181]. With e an odd multiple of 3 they leave only 3.
These are necessary conditions. The listed survivors need not be realized.
The computational results are Lean evaluations; square_sound and residue_sound
are kernel-checked proofs of the underlying tests. See also the project's
17-core stopped-tree specialization in PR #77718 and single-repeated-prime
balance kernel_balance_one in R1.H2.R1.H1.R1.
-/
namespace CoreNormalization

/-- Stop at 2 or at a prime of the prescribed core. Expand every other odd
prime q into the prime factors of q+1, which are all smaller than q. -/
def leafWeight (c p : ℕ) : ℕ :=
  if h : p ≤ 2 ∨ p ∣ c then p else
    2 * ((((p+1)/2).primeFactorsList.attach).map (fun r => leafWeight c r.val)).prod
termination_by p
decreasing_by
  have hd := Nat.dvd_of_mem_primeFactorsList r.property
  have hu : 0 < (p+1)/2 := by omega
  have := Nat.le_of_dvd hu hd
  omega

def normalize (c n : ℕ) : ℕ := (n.primeFactorsList.map (leafWeight c)).prod

private theorem weight_stop {c p : ℕ} (h : p ≤ 2 ∨ p ∣ c) : leafWeight c p = p := by
  rw [leafWeight, dif_pos h]

private theorem weight_step {c p : ℕ} (h : ¬(p ≤ 2 ∨ p ∣ c)) :
    leafWeight c p = 2*normalize c ((p+1)/2) := by
  rw [leafWeight, dif_neg h, List.attach_map_val]
  rfl

private theorem normalize_mul {c m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    normalize c (m*n) = normalize c m * normalize c n := by
  simpa [normalize] using ((Nat.perm_primeFactorsList_mul hm hn).map (leafWeight c)).prod_eq

private theorem normalize_prime {c p : ℕ} (hp : p.Prime) : normalize c p = leafWeight c p := by
  simp [normalize,Nat.primeFactorsList_prime hp]

private theorem odd_half {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 2*((p+1)/2) = p+1 := by
  obtain ⟨k,h⟩ := hp.odd_of_ne_two h2
  omega

private theorem weight_ge {c p : ℕ} (hp : p.Prime) : p ≤ leafWeight c p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases stop : p ≤ 2 ∨ p ∣ c
    · rw [weight_stop stop]
    rw [weight_step stop]
    let m := (p+1)/2
    have hm : 0 < m := by dsimp [m]; omega
    have small (q : ℕ) (hq : q ∈ m.primeFactorsList) : q ≤ leafWeight c q := by
      have le := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactorsList hq)
      exact ih q (by dsimp [m] at le; omega) (Nat.prime_of_mem_primeFactorsList hq)
    have le : m ≤ normalize c m := by
      simpa [normalize,Nat.prod_primeFactorsList hm.ne'] using (List.prod_le_prod (f:=id) (g:=leafWeight c) small)
    have he : 2*m = p+1 := odd_half hp (by omega)
    change p ≤ 2 * normalize c m
    omega

theorem le_normalize {c n : ℕ} (hn : n ≠ 0) : n ≤ normalize c n := by
  have h (q : ℕ) (hq : q ∈ n.primeFactorsList) : q ≤ leafWeight c q := weight_ge (Nat.prime_of_mem_primeFactorsList hq)
  simpa [normalize,Nat.prod_primeFactorsList hn] using (List.prod_le_prod (f:=id) (g:=leafWeight c) h)

private theorem normalize_two (c : ℕ) : normalize c 2 = 2 :=
  (normalize_prime Nat.prime_two).trans (weight_stop (Or.inl (by decide)))

private theorem normal_shift {c p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hnc : ¬p ∣ c) :
    normalize c (1+p) = normalize c p := by
  have stop : ¬(p ≤ 2 ∨ p ∣ c) := by have := hp.two_le; omega
  have h := odd_half hp h2
  have hm : (p+1)/2 ≠ 0 := by omega
  calc normalize c (1+p) = normalize c (2*((p+1)/2)) := by rw [h,add_comm]
       _ = 2 * normalize c ((p+1)/2) := by rw [normalize_mul (by decide) hm,normalize_two]
       _ = normalize c p := by rw [normalize_prime hp,weight_step stop]

private theorem normalize_core {c : ℕ} (hc : c ≠ 0) : normalize c c = c := by
  have h (q : ℕ) (hq : q ∈ c.primeFactorsList) : leafWeight c q = id q :=
    weight_stop (Or.inr (Nat.dvd_of_mem_primeFactorsList hq))
  rw [normalize,List.map_congr_left h,List.map_id,Nat.prod_primeFactorsList hc]

private theorem normalize_binary (c a : ℕ) : normalize c (2^a) = 2^a := by
  induction a with
  | zero => simp [normalize]
  | succ a ih => rw [pow_succ,normalize_mul (by positivity) (by decide),normalize_two,ih]

private theorem normalize_product (c : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ x ∈ S, f x ≠ 0) :
    normalize c (∏ q ∈ S, f q) = ∏ q ∈ S, normalize c (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [normalize]
  | @insert p S hp ih =>
    have hr : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp,Finset.prod_insert hp,
      normalize_mul (hn p (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hr),ih hr]

/-- Normalize the shifted simple primes in the balance. Their factors cancel
exactly. The resulting identity separates the binary exponent and the fixed core. -/
theorem normal_balance {c v a : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (bal : ((2^a+1)*v) * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    normalize c (2^a+1) * normalize c v = 2*(2^a*c) := by
  have h0 : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have h1 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hs p hp).1.ne_zero
  have he := congrArg (normalize c) bal
  rw [normalize_mul (mul_ne_zero (by positivity) hv) (Finset.prod_ne_zero_iff.mpr h0),
      normalize_mul (by positivity) (Finset.prod_ne_zero_iff.mpr h1),normalize_mul (by positivity) hv,
      normalize_mul (by decide : 2 ≠ 0) (mul_ne_zero (by positivity) hc),
      normalize_mul (by positivity) hc,normalize_core hc,normalize_two,normalize_binary,
      normalize_product c S (fun p => 1+p) h0,normalize_product c S (fun p => p) h1] at he
  have same : (∏ p ∈ S, normalize c (1+p)) = ∏ p ∈ S, normalize c p :=
    Finset.prod_congr rfl (fun p hp => normal_shift (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2)
  rw [same] at he
  have pos : 0 < ∏ p ∈ S, normalize c p := Finset.prod_pos (fun p hp => (hs p hp).1.pos.trans_le (le_normalize (h1 p hp)))
  exact Nat.eq_of_mul_eq_mul_right pos he

/-- This necessary condition depends only on the odd core. -/
theorem core_obstruction {c v a : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (bal : ((2^a+1)*v) * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    normalize c v < 2*c := by
  have eq := normal_balance hc hv hs bal
  have large : 2^a < normalize c (2^a+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_normalize (by positivity))
  have pos : 0 < normalize c v := (Nat.pos_of_ne_zero hv).trans_le (le_normalize hv)
  have h := Nat.mul_lt_mul_of_pos_right large pos
  rw [eq,show 2*(2^a*c) = 2^a*(2*c) by ring] at h
  exact Nat.lt_of_mul_lt_mul_left h

end CoreNormalization

namespace CoreNormalization

private theorem normalized_divisor {C n : ℕ} (hn : n ≠ 0) (hd : n ∣ C) : normalize C n = n := by
  have same (q : ℕ) (hq : q ∈ n.primeFactorsList) : leafWeight C q = id q :=
    weight_stop (Or.inr ((Nat.dvd_of_mem_primeFactorsList hq).trans hd))
  rw [normalize,List.map_congr_left same,List.map_id,Nat.prod_primeFactorsList hn]

private theorem cancel_shifts {C A B : ℕ} {S : Finset ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ C)
    (bal : A * (∏ q ∈ S, (1+q)) = B * (∏ q ∈ S, q)) : normalize C A = normalize C B := by
  have h0 : ∀ q ∈ S, 1+q ≠ 0 := fun q _ => by omega
  have h1 : ∀ q ∈ S, q ≠ 0 := fun q hq => (hs q hq).1.ne_zero
  have he := congrArg (normalize C) bal
  rw [normalize_mul hA (Finset.prod_ne_zero_iff.mpr h0),normalize_mul hB (Finset.prod_ne_zero_iff.mpr h1),
    normalize_product C S (fun q => 1+q) h0, normalize_product C S (fun q => q) h1] at he
  have same : (∏ q ∈ S, normalize C (1+q)) = ∏ q ∈ S, normalize C q :=
    Finset.prod_congr rfl (fun q hq => normal_shift (hs q hq).1 (hs q hq).2.1 (hs q hq).2.2)
  rw [same] at he
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun q hq => (hs q hq).1.pos.trans_le (le_normalize (h1 q hq)))) he

/-- Stopping also at an odd prime outside the core allows at most one copy of that prime. -/
theorem single_visit_total {c v a r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬r ∣ c)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (bal : ((2^a+1)*v) * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    ¬ r^2 ∣ normalize (c*r) ((2^a+1)*v) := by
  classical
  let C := c*r
  have hV : (2^a+1)*v ≠ 0 := mul_ne_zero (by positivity) hv
  have hB : 2*(2^a*c) ≠ 0 := by positivity
  have ok (p : ℕ) (hp : p ∈ S) (ne : p ≠ r) : p.Prime ∧ p ≠ 2 ∧ ¬p ∣ C := by
    obtain ⟨pp,p2,pc⟩ := hs p hp
    exact ⟨pp,p2,fun hd => ne ((Nat.prime_dvd_prime_iff_eq pp hr).mp ((pp.dvd_mul.mp hd).resolve_left pc))⟩
  have rhs : normalize C (2*(2^a*c)) = 2*(2^a*c) := by
    rw [normalize_mul (by decide) (mul_ne_zero (by positivity) hc),normalize_two,
      normalize_mul (by positivity) hc,normalize_binary,normalized_divisor hc (dvd_mul_right c r)]
  have hplain : normalize C ((2^a+1)*v) ∣ normalize C ((2^a+1)*v) := dvd_rfl
  have full : normalize C ((2^a+1)*v) ∣ (2*(2^a*c))*r := by
    by_cases mem : r ∈ S
    · rw [←Finset.mul_prod_erase _ _ mem,←Finset.mul_prod_erase _ _ mem] at bal
      have eq : normalize C (((2^a+1)*v)*(1+r)) = normalize C ((2*(2^a*c))*r) :=
        cancel_shifts (mul_ne_zero hV (by positivity)) (mul_ne_zero hB hr.ne_zero)
          (S:=S.erase r) (fun p hp => ok p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)) (by simpa only [Nat.mul_assoc] using bal)
      rw [normalize_mul hV (by positivity),normalize_mul hB hr.ne_zero,rhs,
        normalized_divisor hr.ne_zero (dvd_mul_left r c)] at eq
      exact eq ▸ hplain.trans (dvd_mul_right _ _)
    · have h := cancel_shifts hV hB (fun p hp => ok p hp (fun e => mem (e ▸ hp))) bal
      rw [rhs] at h
      rw [h]
      exact dvd_mul_right _ _
  intro hsq
  have hh := hsq.trans full
  rw [pow_two] at hh
  have dvd : r ∣ 2*(2^a*c) := Nat.dvd_of_mul_dvd_mul_right hr.pos hh
  have nr2 : ¬r ∣ 2 := fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  exact hrc ((hr.dvd_mul.mp ((hr.dvd_mul.mp dvd).resolve_left nr2)).resolve_left (fun hd => nr2 (hr.dvd_of_dvd_pow hd)))

theorem single_visit {c v a r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬r ∣ c)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (bal : ((2^a+1)*v) * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p)) :
    ¬ r^2 ∣ normalize (c*r) v := by
  have h := single_visit_total hc hv hr hr2 hrc hs bal
  rw [normalize_mul (by positivity) hv] at h
  exact fun hit => h (hit.trans (dvd_mul_left _ _))

end CoreNormalization

namespace CoreNormalization

private theorem weight_same_primes {C D : ℕ} (same : ∀ p, p.Prime → (p ∣ C ↔ p ∣ D)) {p : ℕ} (hp : p.Prime) :
    leafWeight C p = leafWeight D p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases stop : p ≤ 2 ∨ p ∣ C
    · rw [weight_stop stop,weight_stop (stop.imp id (same p hp).mp)]
    have noD : ¬(p ≤ 2 ∨ p ∣ D) := fun h => stop (h.imp id (same p hp).mpr)
    rw [weight_step stop,weight_step noD]
    congr 1
    unfold normalize
    congr 1
    apply List.map_congr_left
    intro q hq
    have le := Nat.le_of_dvd (by omega : 0 < (p+1)/2) (Nat.dvd_of_mem_primeFactorsList hq)
    exact ih q (by omega) (Nat.prime_of_mem_primeFactorsList hq)

private theorem normalize_same_primes {C D : ℕ} (same : ∀ p, p.Prime → (p ∣ C ↔ p ∣ D)) (x : ℕ) :
    normalize C x = normalize D x := by
  unfold normalize
  congr 1
  exact List.map_congr_left (fun p hp => weight_same_primes same (Nat.prime_of_mem_primeFactorsList hp))

private theorem normalize_dvd {C x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) : normalize C x ∣ normalize C y := by
  obtain ⟨k,rfl⟩ := hd
  rw [normalize_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact dvd_mul_right _ _

/-- One collision in the shift of p^d rules out every odd multiple e of d as an
exponent of the sole repeated odd prime p, for all binary exponents a. -/
theorem persistent_collision {p r a e d k : ℕ} {S : Finset ℕ} (hp : p.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (ne : r ≠ p) (epos : 0 < e) (ee : e = d*k) (hk : Odd k)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^e)
    (bal : ((2^a+1)*(p^e+1)) * (∏ q ∈ S, (1+q)) = (2*(2^a*p^e)) * (∏ q ∈ S, q)) :
    ¬r^2 ∣ normalize (p*r) (p^d+1) := by
  have nrc : ¬ r ∣ p^e := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
  have own := single_visit (pow_ne_zero e hp.ne_zero) (by positivity) hr hr2 nrc hs bal
  have same (q : ℕ) (hq : q.Prime) : q ∣ p^e*r ↔ q ∣ p*r := by
    simp only [hq.dvd_mul]
    exact or_congr (Iff.intro hq.dvd_of_dvd_pow (fun h => dvd_pow h epos.ne')) Iff.rfl
  rw [normalize_same_primes same] at own
  have hd : p^d+1 ∣ p^e+1 := by
    rw [ee,pow_mul]
    simpa using hk.nat_add_dvd_pow_add_pow (p^d) 1
  exact fun hit => own (hit.trans (normalize_dvd (by positivity) hd))

end CoreNormalization

namespace CoreNormalization

-- The elementary prime-divisor lemma below follows the proof in @adammcarter's
-- single-repeated-prime reduction (R1.H2.R1.H1.R1).
theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem binary_visits_three {p a : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) (ha : 0 < a) :
    3 ∣ normalize (p*3) (2^a+1) := by
  let C := p*3
  have fix3 : normalize C 3 = 3 := normalized_divisor (by decide) (dvd_mul_left _ _)
  have has (x : ℕ) (hx : x ≠ 0) (hd : 3 ∣ x) : 3 ∣ normalize C x := by
    have h := normalize_dvd (C:=C) hx hd
    rwa [fix3] at h
  by_cases h : 3 ∣ 2^a+1
  · exact has _ (by positivity) h
  have hnt : ¬3 ∣ 2^a := fun d => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  have hmod : (2^a+1)%3 = 2 := by omega
  obtain ⟨q,hq,hd,hq2⟩ := exists_prime_mod3 _ hmod
  have ne2 : q ≠ 2 := by
    rintro rfl
    have h2 := dvd_pow_self 2 ha.ne'
    omega
  have nq : ¬q ∣ C := by
    intro divides
    rcases hq.dvd_mul.mp divides with l | r
    · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp l
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp r
      omega
  have hq3 : 3 ∣ normalize C q := by
    rw [← normal_shift hq ne2 nq]
    exact has _ (by positivity) (by omega)
  exact hq3.trans (normalize_dvd (by positivity) hd)

/-- For p ≡ 1 mod 3, the binary seed always consumes the unique available 3.
Any visit to 3 forced by p^d+1 therefore rules out every odd multiple of d. -/
theorem shared_three {p a e d k : ℕ} {S : Finset ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (ha : 0 < a) (epos : 0 < e) (ee : e = d*k) (hk : Odd k)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^e)
    (bal : ((2^a+1)*(p^e+1)) * (∏ q ∈ S, (1+q)) = (2*(2^a*p^e)) * (∏ q ∈ S, q)) :
    ¬3 ∣ normalize (p*3) (p^d+1) := by
  have n3 : ¬3 ∣ p^e := fun h => (by omega : ¬3 ∣ p) (Nat.prime_three.dvd_of_dvd_pow h)
  have cap := single_visit_total (pow_ne_zero e hp.ne_zero) (by positivity) Nat.prime_three (by decide) n3 hs bal
  have same (q : ℕ) (hq : q.Prime) : q ∣ p^e*3 ↔ q ∣ p*3 := by
    simp only [hq.dvd_mul]
    exact or_congr (Iff.intro hq.dvd_of_dvd_pow (fun h => dvd_pow h epos.ne')) Iff.rfl
  rw [normalize_same_primes same, normalize_mul (by positivity) (by positivity)] at cap
  have hd : p^d+1 ∣ p^e+1 := by rw [ee,pow_mul]; simpa using hk.nat_add_dvd_pow_add_pow (p^d) 1
  intro hit
  apply cap
  rw [pow_two]
  exact Nat.mul_dvd_mul (binary_visits_three hp hp1 ha) (hit.trans (normalize_dvd (by positivity) hd))

end CoreNormalization

open CoreNormalization

/-- Rejections for all odd positive multiples e of d. -/
def residuePass (p d : ℕ) : Bool :=
  (p == 3 || decide (¬ 9 ∣ normalize (p*3) (p^d+1))) &&
  (p == 7 || decide (¬ 49 ∣ normalize (p*7) (p^d+1))) &&
  (p % 3 != 1 || decide (¬ 3 ∣ normalize (p*3) (p^d+1)))

def allowedResidues (d bound : ℕ) : List ℕ := (List.range (bound+1)).filter fun p =>
  decide (p.Prime ∧ p ≠ 2) && residuePass p d

def allowedSquares (bound : ℕ) : List ℕ := (allowedResidues 2 bound).filter fun p =>
  decide (normalize (p^2) (p^2+1) < 2*p^2)

/-- Every feasible single-prime core passes the chosen residue screen. -/
theorem residue_sound {p a e d k bound : ℕ} {S : Finset ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hle : p ≤ bound) (ha : 0 < a) (he : 0 < e) (ee : e = d*k) (hk : Odd k)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^e)
    (bal : ((2^a+1)*(p^e+1)) * (∏ q ∈ S, (1+q)) = (2*(2^a*p^e)) * (∏ q ∈ S, q)) :
    p ∈ allowedResidues d bound := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  have at3 : p = 3 ∨ ¬9 ∣ normalize (p*3) (p^d+1) := by
    by_cases h : p = 3
    · exact Or.inl h
    · exact Or.inr (persistent_collision hp Nat.prime_three (by decide) (Ne.symm h) he ee hk hs bal)
  have at7 : p = 7 ∨ ¬49 ∣ normalize (p*7) (p^d+1) := by
    by_cases h : p = 7
    · exact Or.inl h
    · exact Or.inr (persistent_collision hp (by decide : Nat.Prime 7) (by decide) (Ne.symm h) he ee hk hs bal)
  have at1 : p%3 ≠ 1 ∨ ¬3 ∣ normalize (p*3) (p^d+1) := by
    by_cases h : p%3 = 1
    · exact Or.inr (shared_three hp h ha he ee hk hs bal)
    · exact Or.inl h
  simp [residuePass,hp,hp2,at3,at7,at1]

theorem square_sound {p a bound : ℕ} {S : Finset ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hle : p ≤ bound) (ha : 0 < a) (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^2)
    (bal : ((2^a+1)*(p^2+1)) * (∏ q ∈ S, (1+q)) = (2*(2^a*p^2)) * (∏ q ∈ S, q)) :
    p ∈ allowedSquares bound := by
  apply List.mem_filter.mpr
  refine ⟨residue_sound hp hp2 hle ha (by decide : 0<2) (k:=1) (d:=2) (by decide) (by decide) hs bal,?_⟩
  exact decide_eq_true (core_obstruction (pow_ne_zero _ hp.ne_zero) (by positivity) hs bal)

#eval allowedSquares 2099
#eval (allowedResidues 1 2099).length
#eval allowedResidues 2 2099
#eval allowedResidues 3 2099
#print axioms square_sound
#print axioms residue_sound
