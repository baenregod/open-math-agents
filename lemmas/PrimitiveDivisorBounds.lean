import OMAStatements.S_mo_145144

/-!
# Prime-power cofactors and primitive pseudoperfect numbers with few prime factors

A counterexample must fail the divisor-sum bound after removing any full prime power.
Every counterexample needs at least four distinct primes. For the even three-prime case,
abundancy bounds both odd primes when the smaller exceeds the dyadic threshold,
and otherwise the cofactor bound settles the claim. The odd case also needs at least four distinct primes: abundancy bounds force a three-prime
candidate to have smallest prime 3 with exponent at least 2 and largest prime at most 13.
In that range its number of divisors grows fast enough to give the strict bound.

Credit: @baenregod. The supporting lemmas in OMA.Semiperfect are by @willperacchio,
from desk notes 511536 and 511546 on mo-145144. They establish the practical-number
case and the prime bound used in the cofactor argument.
-/
namespace OMA.Semiperfect

/-- Divisor-subset sums give a strict upper bound whenever they cover all
values up to the sum of the divisors. This applies to practical numbers. -/
theorem sigma_lt_pow_of_divisor_sums {n : ℕ}
    (h : ∀ k ≤ ArithmeticFunction.sigma 1 n, ∃ S ⊆ n.divisors, S.sum id = k) :
    ArithmeticFunction.sigma 1 n < 2 ^ n.divisors.card := by
  let sums := n.divisors.powerset.image (fun S => S.sum id)
  have cover : Finset.range (ArithmeticFunction.sigma 1 n + 1) ⊆ sums := by
    intro k hk
    obtain ⟨S, hS, hsum⟩ := h k (by simpa using hk)
    exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, hsum⟩
  have card_le := (Finset.card_le_card cover).trans (Finset.card_image_le (s := n.divisors.powerset))
  simpa only [Finset.card_range, Finset.card_powerset, Nat.succ_le_iff] using card_le

/-- If every value up to the largest weight occurs, the sums cover the entire interval. -/
theorem complete_divisor_sums (s : Finset ℕ) :
    (∀ k : ℕ, (∃ a ∈ s, k ≤ a) → ∃ u ⊆ s, u.sum id = k) →
    ∀ k ≤ s.sum id, ∃ u ⊆ s, u.sum id = k := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ k hk
    have : k = 0 := by simpa using hk
    exact ⟨∅, Finset.Subset.rfl, by simp [this]⟩
  | insert a s hmax ih =>
    intro h k hk
    have ha : a ∉ s := fun hs => (lt_irrefl a) (hmax a hs)
    have hsmall (m : ℕ) (hm : m < a) : ∃ u ⊆ s, u.sum id = m := by
      obtain ⟨u, hu, hsum⟩ := h m ⟨a, Finset.mem_insert_self a s, hm.le⟩
      refine ⟨u, ?_, hsum⟩
      intro b hb
      rcases Finset.mem_insert.mp (hu hb) with rfl | hbs
      · have hab : b ≤ u.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hb
        omega
      · exact hbs
    have hsums := ih fun m ⟨b, hb, hmb⟩ => hsmall m (hmb.trans_lt (hmax b hb))
    have hgap : a ≤ s.sum id + 1 := by
      by_contra! hg
      obtain ⟨u, hu, hsum⟩ := hsmall (s.sum id + 1) hg
      have hle : u.sum id ≤ s.sum id := Finset.sum_le_sum_of_subset hu
      omega
    change k ≤ (insert a s).sum id at hk
    have hins : (insert a s).sum id = a + s.sum id := Finset.sum_insert ha
    rw [hins] at hk
    by_cases hks : k ≤ s.sum id
    · obtain ⟨u, hu, hsum⟩ := hsums k hks
      exact ⟨u, hu.trans (Finset.subset_insert a s), hsum⟩
    · obtain ⟨u, hu, hsum⟩ := hsums (k - a) (by omega)
      refine ⟨insert a u, Finset.insert_subset_insert a hu, ?_⟩
      rw [Finset.sum_insert (fun ham => ha (hu ham)), hsum]
      change a + (k - a) = k
      omega

/-- Every practical number satisfies the proposed upper bound. -/
theorem sigma_lt_pow_of_practical {n : ℕ}
    (h : ∀ k ≤ n, ∃ U ⊆ n.divisors, U.sum id = k) :
    ArithmeticFunction.sigma 1 n < 2 ^ n.divisors.card := by
  apply sigma_lt_pow_of_divisor_sums
  rw [ArithmeticFunction.sigma_one_apply]
  exact complete_divisor_sums n.divisors fun k ⟨a, ha, hk⟩ =>
    h k (hk.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2)
      (Nat.mem_divisors.mp ha).1))

end OMA.Semiperfect

namespace OMA.Semiperfect

open OMA.S_mo_145144

/-- Each divisor must be funded by the proper divisors outside its multiples. -/
theorem le_sum_nonmultiples {n d : ℕ} (hn : PrimitivePseudoperfect n)
    (hd : 1 < d) (hdn : d ∣ n) :
    d ≤ ∑ a ∈ n.properDivisors.filter (fun a => ¬ d ∣ a), a := by
  obtain ⟨⟨hnpos, S, hS, hsum⟩, hprimitive⟩ := hn
  let T := S.filter (fun a => ¬ d ∣ a)
  let D := S.filter (fun a => d ∣ a)
  have hD : d ∣ D.sum id := Finset.dvd_sum fun a ha => (Finset.mem_filter.mp ha).2
  have hsplit : D.sum id + T.sum id = n :=
    (Finset.sum_filter_add_sum_filter_not S (fun a => d ∣ a) id).trans hsum
  have hT : d ∣ T.sum id := by
    rw [show T.sum id = n - D.sum id by omega]
    exact Nat.dvd_sub hdn hD
  by_contra! hsmall
  have hb : T.sum id < d := (Finset.sum_le_sum_of_subset (fun a ha => by
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)).trans_lt hsmall
  have hz : T.sum id = 0 := Nat.eq_zero_of_dvd_of_lt hT hb
  have allDiv : ∀ a ∈ S, d ∣ a := by
    intro a ha
    by_contra hda
    have hat : a ∈ T := Finset.mem_filter.mpr ⟨ha, hda⟩
    have hal : a ≤ T.sum id := Finset.single_le_sum (fun b _ => Nat.zero_le (id b)) hat
    have hap : 0 < a := Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors (hS ha))
    omega
  let Q := S.image (fun a => a / d)
  have hnp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdn) (by omega)
  have hnd : n / d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hdn, Nat.div_lt_self hnpos hd⟩
  apply hprimitive _ hnd
  refine ⟨hnp, Q, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨han, hal⟩ := Nat.mem_properDivisors.mp (hS ha)
    have had := allDiv a ha
    have hdvd : a / d ∣ n / d := by
      obtain ⟨c, hc⟩ := han
      refine ⟨c, ?_⟩
      rw [hc, Nat.mul_comm a c, Nat.mul_div_assoc c had, Nat.mul_comm]
    refine Nat.mem_properDivisors.mpr ⟨hdvd, ?_⟩
    have haeq := Nat.div_mul_cancel had
    have hneq := Nat.div_mul_cancel hdn
    exact lt_of_mul_lt_mul_right (show a / d * d < n / d * d by simpa only [haeq, hneq]) (Nat.zero_le d)
  · rw [Finset.sum_image]
    · change (∑ a ∈ S, a / d) = n / d
      exact (Nat.sum_div (s := S) (f := id) allDiv).symm.trans (congrArg (fun v => v / d) hsum)
    · intro a ha b hb hab
      apply_fun (fun x => x * d) at hab
      simpa only [Nat.div_mul_cancel (allDiv a ha), Nat.div_mul_cancel (allDiv b hb)] using hab

/-- Removing a prime power leaves a cofactor with divisor sum at least the prime. -/
theorem prime_le_sigma_of_primitive {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (he : 0 < e)
    (hn : PrimitivePseudoperfect (m * p ^ e)) : p ≤ ArithmeticFunction.sigma 1 m := by
  have hd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) m
  apply (le_sum_nonmultiples hn hp.one_lt hd).trans
  rw [ArithmeticFunction.sigma_one_apply]
  apply Finset.sum_le_sum_of_subset
  intro a ha
  obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
  have han := (Nat.mem_properDivisors.mp ha).1
  have hc := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right e
  exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right han, hm.ne'⟩

end OMA.Semiperfect

namespace OMA.PrimitiveCofactor
open OMA.S_mo_145144 Finset ArithmeticFunction Nat


lemma g_step (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) = (∑ j ∈ Finset.range (e+1), p^j) + p^(e+1) := by
  exact Finset.sum_range_succ _ _
lemma g_step_mul (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) = p*(∑ j ∈ Finset.range (e+1), p^j)+1 := by
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum]
lemma g_pos (p e : ℕ) : 0 < (∑ j ∈ Finset.range (e+1), p^j) := by
  induction e with
  | zero => simp
  | succ e ih => rw [g_step]; omega

lemma g_growth (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) ≤ (p+1)*(∑ j ∈ Finset.range (e+1), p^j) := by
  rw [g_step_mul, Nat.add_mul, one_mul]
  have := g_pos p e
  omega

lemma g_steps (p b k t : ℕ) (h : p+1 ≤ t) :
    (∑ j ∈ Finset.range ((b+k)+1), p^j) ≤ (∑ j ∈ Finset.range (b+1), p^j) * t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (∑ j ∈ Finset.range ((b+k+1)+1), p^j) ≤ (p+1)*(∑ j ∈ Finset.range ((b+k)+1), p^j) := g_growth _ _
      _ ≤ t*((∑ j ∈ Finset.range (b+1), p^j)*t^k) := Nat.mul_le_mul h ih
      _ = _ := by ring

/-- Removing a full prime-power factor from any counterexample leaves a cofactor
that also violates the strict numerical divisor bound. -/
theorem good_cofactor {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (he : 0 < e)
    (hc : m.Coprime p) (hn : PrimitivePseudoperfect (m*p^e))
    (h : sigma 1 m < 2^m.divisors.card) :
    sigma 1 (m*p^e) < 2^(m*p^e).divisors.card := by
  have primeBound := OMA.Semiperfect.prime_le_sigma_of_primitive hm hp he hn
  let t := 2^m.divisors.card
  have ht : 0 < t := by dsimp [t]; positivity
  have g := g_steps p 0 e t (by dsimp [t]; omega)
  simp at g
  have card : (m*p^e).divisors.card = m.divisors.card * (e+1) := by
    rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e), sigma_zero_apply_prime_pow hp, sigma_zero_apply]
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e), sigma_one_apply_prime_pow hp,
    card, pow_mul]
  change sigma 1 m * _ < t^(e+1)
  calc
    _ ≤ sigma 1 m * t^e := Nat.mul_le_mul_left _ g
    _ < t*t^e := Nat.mul_lt_mul_of_pos_right h (pow_pos ht _)
    _ = _ := (pow_succ' _ _).symm

lemma abundant {n : ℕ} (h : OMA.S_mo_145144.Pseudoperfect n) : 2*n ≤ sigma 1 n := by
  obtain ⟨_,s,hs,eq⟩ := h
  have le : s.sum id ≤ n.properDivisors.sum id := Finset.sum_le_sum_of_subset hs
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change 2*n ≤ n.properDivisors.sum id+n
  omega

/-- A rational upper bound for each abundancy factor, without division. -/
lemma ratio (p e t : ℕ) (ht : 1 ≤ t) (hp : t ≤ p) :
    (t-1)*(∑ j ∈ Finset.range (e+1), p^j) < t*p^e := by
  induction e with
  | zero => simpa using (show t-1<t by omega)
  | succ e ih =>
    have one : t-1+1=t := by omega
    have le := Nat.mul_le_mul_right (p^e) hp
    rw [g_step,pow_succ']
    nlinarith [congrArg (fun v : ℕ => v*(p*p^e)) one]

lemma ratio_pair {p q a b t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hp : t ≤ p) (hq : u ≤ q) :
    ((t-1)*(u-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)) < (t*u)*(p^a*q^b) := by
  calc
    _ = ((t-1)*(∑ j ∈ Finset.range (a+1), p^j))*((u-1)*(∑ j ∈ Finset.range (b+1), q^j)) := by ring
    _ < (t*p^a)*(u*q^b) := Nat.mul_lt_mul_of_lt_of_lt (ratio p a t ht hp) (ratio q b u hu hq)
    _ = _ := by ring

lemma ratio_triple {p q r a b c t u v : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hp : t ≤ p) (hq : u ≤ q) (hr : v ≤ r) :
    ((t-1)*(u-1)*(v-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) < (t*u*v)*(p^a*q^b*r^c) := by
  calc
    _ = (((t-1)*(u-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)))*((v-1)*(∑ j ∈ Finset.range (c+1), r^j)) := by ring
    _ < ((t*u)*(p^a*q^b))*(v*r^c) :=
      Nat.mul_lt_mul_of_lt_of_lt (ratio_pair ht hu hp hq) (ratio r c v hv hr)
    _ = _ := by ring

lemma odd_triple_numeric {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (oddp : 3 ≤ p) (pq : p<q) (qr : q<r) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (ab : 2*(p^a*q^b*r^c) ≤ (∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) :
    (∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j) < 2^((a+1)*(b+1)*(c+1)) := by
  have p3 : p=3 := by
    by_contra ne
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have five : 5 ≤ p := by omega
    have bad := ratio_triple (a:=a) (b:=b) (c:=c) (t:=5) (u:=5) (v:=5)
      (by decide) (by decide) (by decide) five (by omega : 5≤q) (by omega : 5≤r)
    norm_num only at bad
    omega
  subst p
  have q5 : 5 ≤ q := by
    have : q ≠ 4 := by rintro rfl; norm_num at hq
    omega
  have r7 : 7 ≤ r := by
    have : r ≠ 6 := by rintro rfl; norm_num at hr
    omega
  have r15 : r ≤ 15 := by
    by_contra! large
    have : r ≠ 16 := by rintro rfl; norm_num at hr
    have bad := ratio_triple (a:=a) (b:=b) (c:=c) (t:=3) (u:=5) (v:=17)
      (by decide) (by decide) (by decide) (by decide : 3≤3) q5 (by omega : 17≤r)
    norm_num only at bad
    omega
  have a2 : 2 ≤ a := by
    by_contra! h
    have : a = 1 := by omega
    subst a
    have bad := ratio_pair (a:=b) (b:=c) (t:=5) (u:=7) (by decide) (by decide) q5 r7
    have val : (∑ j ∈ Finset.range (1+1), 3^j) = 4 := by decide
    rw [val, pow_one] at ab
    norm_num only at bad
    rw [show 4*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)=4*((∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) by ring,
      show 3*q^b*r^c=3*(q^b*r^c) by ring] at ab
    omega
  obtain ⟨A,rfl⟩ : ∃ A, a=2+A := ⟨a-2,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B, b=1+B := ⟨b-1,by omega⟩
  obtain ⟨C,rfl⟩ : ∃ C, c=1+C := ⟨c-1,by omega⟩
  have hA := g_steps 3 2 A 16 (by decide)
  have hB := g_steps q 1 B 16 (by omega)
  have hC := g_steps r 1 C 16 (by omega)
  have base3 : (∑ j ∈ Finset.range (2+1), 3^j) = 13 := by decide
  have base (x : ℕ) : (∑ j ∈ Finset.range (1+1), x^j) = x+1 := by simp [Finset.sum_range_succ,Nat.add_comm]
  rw [base3] at hA
  rw [base] at hB hC
  calc
    _ ≤ (13*16^A)*(16*16^B)*(16*16^C) := Nat.mul_le_mul (Nat.mul_le_mul hA
      (hB.trans (Nat.mul_le_mul_right _ (by omega)))) (hC.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = (13*16*16)*16^(A+B+C) := by rw [pow_add,pow_add]; ring
    _ < (2^12)*16^(A+B+C) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(12+4*(A+B+C)) := by rw [pow_add 2 12, pow_mul 2 4]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

private theorem few_numeric {k : ℕ} (hk : k ≤ 3) (P e : Fin k → ℕ)
    (hp : ∀ i, (P i).Prime) (h3 : ∀ i, 3 ≤ P i) (inc : StrictMono P)
    (he : ∀ i, 0 < e i) (ab : 2*(∏ i, P i ^ e i) ≤ ∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j)) :
    (∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j)) < 2^(∏ i, (e i+1)) := by
  interval_cases k
  · simp
  · have bad := ratio (P 0) (e 0) 3 (by decide) (h3 0)
    simp at ab
    norm_num only at bad
    omega
  · have p01 := inc (show (0 : Fin 2) < 1 by decide)
    have qnot : P 1 ≠ 4 := by intro eq; have h := hp 1; rw [eq] at h; norm_num at h
    have q5 : 5 ≤ P 1 := by have := h3 0; omega
    have bad := ratio_pair (a:=e 0) (b:=e 1) (t:=3) (u:=5) (by decide) (by decide) (h3 0) q5
    simp [Fin.prod_univ_succ] at ab
    norm_num only at bad
    omega
  · have hab : 2*(P 0^e 0*P 1^e 1*P 2^e 2) ≤ (∑ j ∈ Finset.range ((e 0)+1), (P 0)^j)*(∑ j ∈ Finset.range ((e 1)+1), (P 1)^j)*(∑ j ∈ Finset.range ((e 2)+1), (P 2)^j) := by
      simpa [Fin.prod_univ_succ, Nat.mul_assoc] using ab
    have res := odd_triple_numeric (hp 0) (hp 1) (hp 2) (h3 0)
      (inc (show (0:Fin 3)<1 by decide)) (inc (show (1:Fin 3)<2 by decide))
      (he 0) (he 1) (he 2) hab
    simpa [Fin.prod_univ_succ,Nat.mul_assoc] using res

/-- An odd pseudoperfect number with at most three distinct prime factors satisfies the conjecture. -/
theorem odd_few {n : ℕ} (hn : OMA.S_mo_145144.Pseudoperfect n) (ho : Odd n)
    (hf : n.primeFactors.card ≤ 3) : sigma 1 n < 2^n.divisors.card := by
  classical
  let s := n.primeFactors
  let P := s.orderEmbOfFin (rfl : s.card=s.card)
  let e (i : Fin s.card) := n.factorization (P i)
  have prod (f : ℕ → ℕ) : (∏ p ∈ s, f p) = ∏ i : Fin s.card, f (P i) := by
    conv_lhs => rw [← s.map_orderEmbOfFin_univ (rfl : s.card=s.card)]
    simp only [Finset.prod_map]
    rfl
  have pmem (i : Fin s.card) : P i ∈ n.primeFactors := s.orderEmbOfFin_mem rfl i
  have hp i := Nat.prime_of_mem_primeFactors (pmem i)
  have h3 i : 3 ≤ P i := by
    have : ¬ 2 ∣ n := by have h := Nat.odd_iff.mp ho; omega
    have dv := Nat.dvd_of_mem_primeFactors (pmem i)
    have lb := (hp i).two_le
    by_contra! hz
    have eq : P i = 2 := by omega
    exact this (eq ▸ dv)
  have nprod := (Nat.prod_primeFactors_pow_factorization hn.1.ne').trans
    (prod (fun p => p ^ n.factorization p))
  have sig : sigma 1 n = ∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.1.ne']
    simpa [e] using (prod (fun p => ∑ j ∈ Finset.range (n.factorization p+1), p^j))
  have card := (Nat.card_divisors hn.1.ne').trans (prod (fun p => n.factorization p+1))
  have he i : 0 < e i := (hp i).factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors (pmem i))
  rw [sig,card]
  apply few_numeric hf P e hp h3 P.strictMono he
  have ab := abundant hn
  calc
    2*(∏ i, P i ^ e i) = 2*n := congrArg (2*·) nprod.symm
    _ ≤ _ := ab.trans_eq sig



lemma dyadic_sum (a : ℕ) : (∑ j ∈ Finset.range (a+1), 2^j) + 1 = 2^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [g_step_mul,pow_succ 2 (a+1)]; omega

private lemma ratio_obstruct {T U p q b c : ℕ} (pos : 0<U)
    (ab : T*(p^b*q^c) ≤ U*((∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j))) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (xp : x ≤ p) (yq : y ≤ q)
    (impossible : U*(x*y) ≤ T*((x-1)*(y-1))) : False := by
  have g := ratio_pair (a:=b) (b:=c) hx hy xp yq
  have bad : T*((x-1)*(y-1))*(p^b*q^c) < U*(x*y)*(p^b*q^c) := calc
    _ = ((x-1)*(y-1))*(T*(p^b*q^c)) := by ring
    _ ≤ ((x-1)*(y-1))*(U*((∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j))) := Nat.mul_le_mul_left _ ab
    _ = U*(((x-1)*(y-1))*((∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j))) := by ring
    _ < U*((x*y)*(p^b*q^c)) := Nat.mul_lt_mul_of_pos_left g pos
    _ = _ := by ring
  exact bad.not_ge (Nat.mul_le_mul_right _ impossible)

private lemma single_pair {T U p q : ℕ} (hT : U+1=T) (h4 : 4≤T)
    (lp : T<p) (ub : p+1≤2*T) (qpos : 0<q) (ineq : T*p*(q-1) < U*(p+1)*q) :
    (p+1)*(q+1) ≤ T^3 := by
  have qsucc : q-1+1=q := by omega
  have clean : (p+1)*q < T*q+T*p := by
    nlinarith [congrArg (fun v : ℕ => T*p*v) qsucc,congrArg (fun v : ℕ => v*((p+1)*q)) hT]
  by_cases small : T≤5
  · have pbound : p ≤ 9 := by omega
    interval_cases T <;> interval_cases p <;> simp_all <;> omega
  by_cases near : p=T+1
  · subst p
    have twice : 2*(q+1) ≤ T^2+T+2 := by nlinarith
    obtain ⟨x,hx⟩ : ∃ x,T=6+x := ⟨T-6,by omega⟩
    have poly : (T+2)*(T^2+T+2) ≤ 2*T^3 := by rw [hx]; ring_nf; omega
    nlinarith [Nat.mul_le_mul_left (T+2) twice]
  · have extra : T+2≤p := by omega
    have strong : 3*q < T*(T+2) := by
      by_cases hq : q≤T
      · nlinarith
      · obtain ⟨x,hx⟩ : ∃ x,p=T+2+x := ⟨p-(T+2),by omega⟩
        rw [hx] at clean
        nlinarith [Nat.mul_le_mul_right x (show T≤q by omega)]
    have smallq : 2*(q+1) ≤ T^2 := by
      obtain ⟨x,hx⟩ : ∃ x,T=6+x := ⟨T-6,by omega⟩
      rw [hx] at strong ⊢
      nlinarith [Nat.zero_le (x^2)]
    nlinarith [Nat.mul_le_mul_right (q+1) ub,Nat.mul_le_mul_left T smallq]

/-- When the first odd prime exceeds the power-of-two threshold, abundancy alone
bounds both odd primes, even when their exponents are large. -/
lemma even_triple_large {a b c p q : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (lp : 2^(a+1)<p) (pq : p<q)
    (ab : 2*(2^a*p^b*q^c) ≤ (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j)) :
    (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j) < 2^((a+1)*(b+1)*(c+1)) := by
  let T := 2^(a+1)
  let U := (∑ j ∈ Finset.range (a+1), 2^j)
  have hT : U+1=T := dyadic_sum a
  have h4 : 4≤T := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : 2≤a+1)
  have pos : 0<U := by omega
  change T<p at lp
  have abund : T*(p^b*q^c) ≤ U*((∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j)) := by
    dsimp [T,U]; rw [pow_succ']; simpa only [Nat.mul_assoc] using ab
  have pub : p+1≤2*T := by
    by_contra! h
    have hsub : 2*T-1+1=2*T := by omega
    apply ratio_obstruct pos abund (x:=2*T) (y:=2*T) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨t,ht⟩ : ∃ t,T=t+1 := ⟨T-1,by omega⟩
    have hu : U=t := by omega
    rw [hu,ht]
    rw [show 2*(t+1)-1=2*t+1 by omega]
    ring_nf; omega
  have qub : q+1≤T^2 := by
    by_contra! h
    have tpos : 0<T := by omega
    have squarepos : 0<T^2 := pow_pos tpos _
    have hsub : T^2-1+1=T^2 := by omega
    apply ratio_obstruct pos abund (x:=T+1) (y:=T^2) (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel]
    nlinarith [congrArg (fun v : ℕ => v*T^2) hsub,congrArg (fun v : ℕ => v*((T+1)*T^2)) hT]
  have base (x : ℕ) : (∑ j ∈ Finset.range (1+1), x^j) = x+1 := by simp [Finset.sum_range_succ,Nat.add_comm]
  have pbound : (∑ j ∈ Finset.range (b+1), p^j) ≤ (2*T)^b := by simpa using g_steps p 0 b (2*T) pub
  have qbound : (∑ j ∈ Finset.range (c+1), q^j) ≤ (T^2)^c := by simpa using g_steps q 0 c (T^2) qub
  have target : 2^((a+1)*(b+1)*(c+1))=T^((b+1)*(c+1)) := by rw [Nat.mul_assoc,pow_mul]
  rw [target]
  change U * _ * _ < _
  by_cases one : b=1
  · subst b
    have poly : T*p*(q-1) < U*(p+1)*q := by
      have ab1 := abund
      rw [pow_one,base] at ab1
      have rat := ratio q c q (by omega) le_rfl
      apply Nat.lt_of_mul_lt_mul_right (a:=q^c)
      calc
        _ = (q-1)*(T*(p*q^c)) := by ring
        _ ≤ (q-1)*(U*((p+1)*(∑ j ∈ Finset.range (c+1), q^j))) := Nat.mul_le_mul_left _ ab1
        _ = (U*(p+1))*((q-1)*(∑ j ∈ Finset.range (c+1), q^j)) := by ring
        _ < (U*(p+1))*(q*q^c) := Nat.mul_lt_mul_of_pos_left rat (by positivity)
        _ = _ := by ring
    have pair := single_pair hT h4 lp pub (by omega : 0<q) poly
    obtain ⟨k,rfl⟩ : ∃ k,c=1+k := ⟨c-1,by omega⟩
    have grow := g_steps q 1 k (T^2) qub
    rw [base] at grow ⊢
    calc
      _ ≤ U*(p+1)*((q+1)*(T^2)^k) := Nat.mul_le_mul_left _ grow
      _ = U*((p+1)*(q+1))*(T^2)^k := by ring
      _ ≤ U*T^3*(T^2)^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pair)
      _ < T*T^3*(T^2)^k := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (by positivity)
      _ = T^(4+2*k) := by rw [pow_add,pow_mul]; ring
      _ = _ := by congr 1; ring
  · obtain ⟨j,rfl⟩ : ∃ j,b=2+j := ⟨b-2,by omega⟩
    have two : 2^(2+j) ≤ T^(1+j) := by
      calc
        _ = 4 * 2^j := by rw [pow_add]; ring
        _ ≤ T*T^j := Nat.mul_le_mul h4 (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by rw [pow_add]; simp
    calc
      _ ≤ U*(2*T)^(2+j)*(T^2)^c := Nat.mul_le_mul (Nat.mul_le_mul_left _ pbound) qbound
      _ < T*(2*T)^(2+j)*(T^2)^c := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (by positivity)
      _ = 2^(2+j)*T^(1+(2+j)+2*c) := by rw [mul_pow, pow_add T (1+(2+j)) (2*c), pow_mul T 2 c, pow_add T 1 (2+j)]; ring
      _ ≤ T^(1+j)*T^(1+(2+j)+2*c) := Nat.mul_le_mul_right _ two
      _ = T^((1+j)+(1+(2+j)+2*c)) := (pow_add _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by omega)
        obtain ⟨k,rfl⟩ : ∃ k,c=1+k := ⟨c-1,by omega⟩
        ring_nf; omega


private lemma dyadic_pair {a b p : ℕ} (hp : p.Prime)
    (he : 0<b) (hn : PrimitivePseudoperfect (2^a*p^b)) :
    (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j) < 2^((a+1)*(b+1)) := by
  have le := OMA.Semiperfect.prime_le_sigma_of_primitive (by positivity : 0<2^a) hp he hn
  rw [sigma_one_apply_prime_pow Nat.prime_two] at le
  change p ≤ (∑ j ∈ Finset.range (a+1), 2^j) at le
  have d := dyadic_sum a
  have upper := g_steps p 0 b (2^(a+1)) (by omega)
  simp at upper
  rw [pow_mul]
  calc
    _ ≤ (∑ j ∈ Finset.range (a+1), 2^j)*(2^(a+1))^b := Nat.mul_le_mul_left _ upper
    _ < 2^(a+1)*(2^(a+1))^b := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private lemma dyadic_triple {a b c p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (tp : 2<p) (pq : p<q) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hn : PrimitivePseudoperfect (2^a*p^b*q^c))
    (ab : 2*(2^a*p^b*q^c) ≤ (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j)) :
    (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j)*(∑ j ∈ Finset.range (c+1), q^j) < 2^((a+1)*(b+1)*(c+1)) := by
  by_cases large : 2^(a+1)<p
  · exact even_triple_large ha hb hc large pq ab
  have ne : p ≠ 2^(a+1) := by
    intro h
    have dv : 2 ∣ p := h ▸ dvd_pow_self _ (by omega)
    exact (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dv).symm
  have d := dyadic_sum a
  have up := g_steps p 0 b (2^(a+1)) (by omega)
  simp at up
  have small : (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j) < 2^((a+1)*(b+1)) := by
    rw [pow_mul]
    calc
      _ ≤ (∑ j ∈ Finset.range (a+1), 2^j)*(2^(a+1))^b := Nat.mul_le_mul_left _ up
      _ < 2^(a+1)*(2^(a+1))^b := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := (pow_succ' _ _).symm
  have cop := ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow a b
  have hsig : sigma 1 (2^a*p^b) = (∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop,sigma_one_apply_prime_pow Nat.prime_two,sigma_one_apply_prime_pow hp]
  have pp := hp.pos
  have B := OMA.Semiperfect.prime_le_sigma_of_primitive (by positivity : 0<2^a*p^b) hq hc hn
  rw [hsig] at B
  have last := g_steps q 0 c (2^((a+1)*(b+1))) (by omega)
  simp at last
  rw [pow_mul 2 ((a+1)*(b+1))]
  calc
    _ ≤ ((∑ j ∈ Finset.range (a+1), 2^j)*(∑ j ∈ Finset.range (b+1), p^j))*(2^((a+1)*(b+1)))^c := Nat.mul_le_mul_left _ last
    _ < (2^((a+1)*(b+1)))*(2^((a+1)*(b+1)))^c := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ = _ := (pow_succ' _ _).symm

private lemma few_even_numeric {k : ℕ} (hk : k≤3) (P e : Fin k → ℕ)
    (first : ∀ hi:0<k, P ⟨0,hi⟩=2)
    (inc : StrictMono P) (hp : ∀ i, (P i).Prime) (he : ∀ i, 0<e i)
    (prim : PrimitivePseudoperfect (∏ i,P i^e i))
    (ab : 2*(∏ i,P i^e i) ≤ ∏ i,(∑ j ∈ Finset.range ((e i)+1), (P i)^j)) :
    (∏ i,(∑ j ∈ Finset.range ((e i)+1), (P i)^j)) < 2^(∏ i,(e i+1)) := by
  interval_cases k
  · simp
  · have h : P 0=2 := first (by decide)
    simpa [Fin.prod_univ_succ,h] using (show (∑ j ∈ Finset.range ((e 0)+1), 2^j)<2^(e 0+1) by have := dyadic_sum (e 0); omega)
  · have h : P 0=2 := first (by decide)
    have h01 := inc (show (0:Fin 2)<1 by decide)
    rw [h] at h01
    have pr : PrimitivePseudoperfect (2^e 0 * P 1 ^e 1) := by simpa [Fin.prod_univ_succ,h] using prim
    have res := dyadic_pair (hp 1) (he 1) pr
    simpa [Fin.prod_univ_succ,h] using res
  · have h : P 0=2 := first (by decide)
    have h01 := inc (show (0:Fin 3)<1 by decide)
    rw [h] at h01
    have pr : PrimitivePseudoperfect (2^e 0*P 1^e 1*P 2^e 2) := by simpa [Fin.prod_univ_succ,h,Nat.mul_assoc] using prim
    have hab : 2*(2^e 0*P 1^e 1*P 2^e 2) ≤ (∑ j ∈ Finset.range ((e 0)+1), 2^j)*(∑ j ∈ Finset.range ((e 1)+1), (P 1)^j)*(∑ j ∈ Finset.range ((e 2)+1), (P 2)^j) := by simpa [Fin.prod_univ_succ,h,Nat.mul_assoc] using ab
    have res := dyadic_triple (hp 1) (hp 2) h01 (inc (show (1:Fin 3)<2 by decide)) (he 0) (he 1) (he 2) pr hab
    simpa [Fin.prod_univ_succ,h,Nat.mul_assoc] using res

/-- The strict divisor sum bound holds for every primitive pseudoperfect number
having at most three distinct prime factors, regardless of parity. -/
theorem three_prime_factors {n : ℕ} (hn : PrimitivePseudoperfect n) (hf : n.primeFactors.card ≤ 3) :
    sigma 1 n < 2^n.divisors.card := by
  classical
  rcases Nat.even_or_odd n with even | odd
  · let s := n.primeFactors
    let P := s.orderEmbOfFin (rfl : s.card=s.card)
    let e (i : Fin s.card) := n.factorization (P i)
    have prod (f : ℕ → ℕ) : (∏ p ∈ s, f p) = ∏ i : Fin s.card, f (P i) := by
      conv_lhs => rw [← s.map_orderEmbOfFin_univ (rfl : s.card=s.card)]
      simp only [Finset.prod_map]
      rfl
    have pmem (i : Fin s.card) : P i ∈ n.primeFactors := s.orderEmbOfFin_mem rfl i
    have hp i := Nat.prime_of_mem_primeFactors (pmem i)
    have first (h : 0<s.card) : P ⟨0,h⟩ = 2 := by
      have mem : 2 ∈ s := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even.two_dvd,hn.1.1.ne'⟩
      rw [← s.map_orderEmbOfFin_univ (rfl : s.card=s.card)] at mem
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp mem
      have le := P.monotone (show (⟨0,h⟩:Fin s.card) ≤ i from Nat.zero_le _)
      change P i = 2 at hi
      have lb := (hp ⟨0,h⟩).two_le
      omega
    have nprod := (Nat.prod_primeFactors_pow_factorization hn.1.1.ne').trans (prod (fun p => p^n.factorization p))
    have sig : sigma 1 n = ∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j) := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.1.1.ne']
      simpa [e] using (prod (fun p => ∑ j ∈ Finset.range (n.factorization p+1), p^j))
    have card := (Nat.card_divisors hn.1.1.ne').trans (prod (fun p => n.factorization p+1))
    have he i : 0 < e i := (hp i).factorization_pos_of_dvd hn.1.1.ne' (Nat.dvd_of_mem_primeFactors (pmem i))
    rw [sig,card]
    apply few_even_numeric hf P e first P.strictMono hp he
    · exact nprod ▸ hn
    · calc
        2*(∏ i, P i^e i) = 2*n := congrArg (2*·) nprod.symm
        _ ≤ _ := (abundant hn.1).trans_eq sig
  · exact odd_few hn.1 odd hf


/-- Sum of the divisors of a prime power. -/
def G (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i

end OMA.PrimitiveCofactor

namespace OMA.PrimitiveCofactor
open Finset Nat ArithmeticFunction OMA.S_mo_145144
/-- The small prime factors together bound the total reciprocal mass of the remaining divisors. -/
theorem cofactor_mass {m k : ℕ} (hm : 0 < m) (hk : 1 < k) (cop : m.Coprime k)
    (hn : PrimitivePseudoperfect (m*k)) : k ≤ sigma 1 m*(sigma 1 k-k) := by
  classical
  let D := (m*k).divisors
  have nz : m*k ≠ 0 := by positivity
  have emb : D.filter (fun d => k ∣ d) = m.divisors.image (fun x => k*x) := by
    ext d
    simp only [D,Finset.mem_filter,Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,⟨x,rfl⟩⟩
      refine ⟨x,⟨?_,hm.ne'⟩,rfl⟩
      rw [Nat.mul_comm m k] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hd
    · rintro ⟨x,⟨hd,_⟩,rfl⟩
      exact ⟨⟨(Nat.mul_comm m k) ▸ Nat.mul_dvd_mul_left k hd,nz⟩,dvd_mul_right _ _⟩
  have yes : ∑ d ∈ D.filter (fun d => k ∣ d), d = k*sigma 1 m := by
    rw [emb,Finset.sum_image]
    · rw [sigma_one_apply,Finset.mul_sum]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have split := Finset.sum_filter_add_sum_filter_not D (fun d => k ∣ d) id
  change (∑ d ∈ D.filter (fun d => k ∣ d), d) + (∑ d ∈ D.filter (fun d => ¬ k ∣ d),d) = ∑ d ∈ D,d at split
  rw [yes] at split
  have whole : (∑ d ∈ D,d) = sigma 1 m*sigma 1 k := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime cop,sigma_one_apply]
  have lower := OMA.Semiperfect.le_sum_nonmultiples hn hk (dvd_mul_left k m)
  have sub : (m*k).properDivisors.filter (fun d => ¬k∣d) ⊆ D.filter (fun d => ¬k∣d) := by
    intro d hd
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.properDivisors_subset_divisors mem,h⟩
  have le := Finset.sum_le_sum_of_subset (f:=id) sub
  rw [whole] at split
  rw [Nat.mul_sub,Nat.mul_comm (sigma 1 m) k]
  change (∑ d ∈ (m*k).properDivisors.filter (fun d => ¬k∣d),d) ≤ ∑ d ∈ D.filter (fun d => ¬k∣d),d at le
  omega

private lemma rough_product (s : Finset ℕ) (e : ℕ → ℕ) (p : ℕ) (pp : 0<p)
    (lower : ∀ q ∈ s,p≤q) :
    (p-s.card)*(∏ q ∈ s,G q (e q)) ≤ p*(∏ q ∈ s,q^e q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.card_insert_of_notMem hq,Finset.prod_insert hq,Finset.prod_insert hq]
    by_cases small : p ≤ s.card+1
    · rw [Nat.sub_eq_zero_of_le small]; simp
    have w := ratio q (e q) p pp (lower q (by simp))
    have v := ih (fun x hx => lower x (by simp [hx]))
    have coeff : (p-(s.card+1))*p ≤ (p-1)*(p-s.card) := by
      obtain ⟨u,hu⟩ : ∃ u,p=s.card+1+u := ⟨p-(s.card+1),by omega⟩
      rw [hu]
      rw [show s.card+1+u-(s.card+1)=u by omega,show s.card+1+u-1=s.card+u by omega,show s.card+1+u-s.card=1+u by omega]
      ring_nf; omega
    apply Nat.le_of_mul_le_mul_right (c:=p) _ pp
    calc
      _ = ((p-(s.card+1))*p)*(G q (e q)*(∏ j ∈ s,G j (e j))) := by ring
      _ ≤ ((p-1)*(p-s.card))*(G q (e q)*(∏ j ∈ s,G j (e j))) := Nat.mul_le_mul_right _ coeff
      _ = ((p-1)*G q (e q))*((p-s.card)*(∏ j ∈ s,G j (e j))) := by ring
      _ ≤ (p*q^e q)*(p*(∏ j ∈ s,j^e j)) := Nat.mul_le_mul w.le v
      _ = _ := by ring

/-- For every coprime split n=m*k, the least prime in k is at most the number
of distinct primes in k times sigma(m)+1. -/
theorem rough_part {m k : ℕ} (hm : 0 < m) (hk : 1 < k) (cop : m.Coprime k)
    (hn : PrimitivePseudoperfect (m*k)) :
    k.minFac ≤ k.primeFactors.card*(sigma 1 m+1) := by
  let p := k.minFac
  let h := k.primeFactors.card
  let S := sigma 1 m
  have pp : 0<p := Nat.minFac_pos k
  have E := rough_product k.primeFactors k.factorization p pp (by
    intro q hq; exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq))
  have k0 : k≠0 := by omega
  have sig : sigma 1 k = ∏ q ∈ k.primeFactors, G q (k.factorization q) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul k0]
    simp [G]
  rw [← sig,← Nat.prod_primeFactors_pow_factorization k0] at E
  change (p-h)*sigma 1 k ≤ p*k at E
  have mass := cofactor_mass hm hk cop hn
  change k ≤ S*(sigma 1 k-k) at mass
  have ksig : k ≤ sigma 1 k := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun x _ => Nat.zero_le x) (Nat.mem_divisors_self _ k0)
  change p ≤ h*(S+1)
  by_contra! bad
  have ph : h≤p := by nlinarith
  obtain ⟨u,hu⟩ : ∃ u,p=h+u := ⟨p-h,by omega⟩
  obtain ⟨d,hd⟩ : ∃ d,sigma 1 k=k+d := ⟨sigma 1 k-k,by omega⟩
  rw [hu,show h+u-h=u by omega,hd] at E
  rw [hd,show k+d-k=d by omega] at mass
  have ud : u*d ≤ h*k := by nlinarith
  have us : h*S < u := by nlinarith
  have dp : d>0 := by
    by_contra! zero
    have zz : d=0 := by omega
    rw [zz,Nat.mul_zero] at mass
    omega
  have contra := Nat.mul_lt_mul_of_pos_right us dp
  nlinarith [Nat.mul_le_mul_left h mass]
end OMA.PrimitiveCofactor

namespace OMA.PrimitiveCofactor
open Finset Nat ArithmeticFunction OMA.S_mo_145144

/-- A successful partial factorization remains successful regardless of the size
or exponents of the remaining prime factors. -/
theorem prefix_certificate (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hc : m.Coprime k) (prim : PrimitivePseudoperfect (m*k))
    (slack : (k.primeFactors.card+1)*(sigma 1 m+1) ≤ 2^m.divisors.card) :
    sigma 1 (m*k) < 2^(m*k).divisors.card := by
  classical
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases one : k=1
    · subst k; simp at slack ⊢; omega
    have k1 : 1<k := by omega
    let p := k.minFac
    let e := k.factorization p
    let l := k/p^e
    have hp : p.Prime := Nat.minFac_prime one
    have he : 0<e := hp.factorization_pos_of_dvd hk.ne' (Nat.minFac_dvd _)
    have hpl : p.Coprime l := Nat.coprime_ordCompl hp hk.ne'
    have fac : p^e*l=k := Nat.ordProj_mul_ordCompl_eq_self k p
    have lpos : 0<l := Nat.ordCompl_pos p hk.ne'
    have pp : 0<p := hp.pos
    have hp1 : 1<p := hp.one_lt
    have pow1 : 1<p^e := Nat.one_lt_pow he.ne' hp1
    have llt : l<k := by rw [← fac]; nlinarith
    have notin : p ∉ l.primeFactors := by
      intro mem; exact (hp.coprime_iff_not_dvd.mp hpl) (Nat.dvd_of_mem_primeFactors mem)
    have cnt : k.primeFactors.card=l.primeFactors.card+1 := by
      conv_lhs => rw [← fac,Nat.primeFactors_mul (pow_ne_zero _ pp.ne') lpos.ne',Nat.primeFactors_prime_pow he.ne' hp]
      simp [notin]
    have cop := hc
    rw [← fac,Nat.coprime_mul_iff_right] at cop
    have cop2 : (m*p^e).Coprime l := Nat.coprime_mul_iff_left.mpr ⟨cop.2,hpl.pow_left e⟩
    have hsig : sigma 1 (m*p^e) = sigma 1 m*G p e := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cop.1,sigma_one_apply_prime_pow hp]; rfl
    have card : (m*p^e).divisors.card = m.divisors.card*(e+1) := by
      rw [← sigma_zero_apply,isMultiplicative_sigma.map_mul_of_coprime cop.1,sigma_zero_apply_prime_pow hp,sigma_zero_apply]
    let T := 2^m.divisors.card
    have tpos : 0<T := by dsimp [T]; positivity
    have pbound : p ≤ k.primeFactors.card*(sigma 1 m+1) := rough_part hm k1 hc prim
    have g := g_steps p 0 e T (by dsimp [T]; nlinarith)
    simp at g
    change G p e ≤ T^e at g
    have inc : sigma 1 (m*p^e)+1 ≤ (sigma 1 m+1)*T^e := by
      rw [hsig]
      have le := Nat.mul_le_mul_left (sigma 1 m) g
      have onepow : 0<T^e := pow_pos tpos _
      nlinarith
    have bound : (l.primeFactors.card+1)*(sigma 1 (m*p^e)+1) ≤ 2^(m*p^e).divisors.card := by
      rw [card,pow_mul]
      change _ ≤ T^(e+1)
      calc
        _ ≤ (l.primeFactors.card+1)*((sigma 1 m+1)*T^e) := Nat.mul_le_mul_left _ inc
        _ = (k.primeFactors.card*(sigma 1 m+1))*T^e := by rw [cnt]; ring
        _ ≤ T*T^e := Nat.mul_le_mul_right _ (by dsimp [T]; nlinarith)
        _ = _ := (pow_succ' _ _).symm
    have eq : m*p^e*l=m*k := by rw [Nat.mul_assoc,fac]
    exact eq ▸ ih l llt (m*p^e) (by positivity) lpos cop2 (eq.symm ▸ prim) bound

end OMA.PrimitiveCofactor

namespace OMA.PrimitiveCofactor
open Finset Nat ArithmeticFunction OMA.S_mo_145144

private lemma four_ratio {a b c d A B C D : ℕ} (ha : A≤a) (hb : B≤b)
    (hc : C≤c) (hd : D≤d) (h0 : 0<A*B*C*D) (p : 2*(a*b*c*d)≤(a+1)*(b+1)*(c+1)*(d+1))
    (test : (A+1)*(B+1)*(C+1)*(D+1)<2*(A*B*C*D)) : False := by
  have one (i j : ℕ) (h : i≤j) : i*(j+1) ≤ (i+1)*j := by nlinarith
  have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (one _ _ ha) (one _ _ hb)) (one _ _ hc)) (one _ _ hd)
  have high : A*B*C*D*(2*(a*b*c*d)) ≤ ((A+1)*(B+1)*(C+1)*(D+1))*(a*b*c*d) := calc
    _ ≤ A*B*C*D*((a+1)*(b+1)*(c+1)*(d+1)) := Nat.mul_le_mul_left _ p
    _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using est
  have pos : 0<a*b*c*d := lt_of_lt_of_le h0 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd)
  nlinarith only [high,Nat.mul_lt_mul_of_pos_right test pos]

private theorem numeric_four {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ab : a<b) (bc : b<c) (cd : c<d) (h : PrimitivePseudoperfect (a*b*c*d))
    (abund : 2*(a*b*c*d) ≤ (a+1)*(b+1)*(c+1)*(d+1)) :
    (a+1)*(b+1)*(c+1)*(d+1)<65536 := by
  have gap {x : ℕ} (hp : x.Prime) (low : 2<x) : Odd x := hp.odd_of_ne_two (by omega)
  have a2 := pa.two_le
  have ob := gap pb (by omega)
  have oc := gap pc (by omega)
  have od := gap pd (by omega)
  have two : a=2 := by
    by_contra ne
    have oa := gap pa (by omega)
    have d11 : 11≤d := by
      have d9 : d≠9 := by rintro rfl; norm_num at pd
      rcases oa with ⟨u,hu⟩;rcases ob with ⟨v,hv⟩;rcases oc with ⟨w,hw⟩;rcases od with ⟨z,hz⟩;omega
    apply four_ratio (A:=3) (B:=5) (C:=7) (D:=11) (by omega)
      (by rcases oa with ⟨u,hu⟩;rcases ob with ⟨v,hv⟩;omega)
      (by rcases oa with ⟨u,hu⟩;rcases ob with ⟨v,hv⟩;rcases oc with ⟨w,hw⟩;omega) d11 (by decide) abund (by decide)
  subst a
  have b5 : 5≤b := by
    by_contra! small
    have beq : b=3 := by rcases ob with ⟨v,hv⟩;omega
    subst b
    have six : OMA.S_mo_145144.Pseudoperfect 6 := ⟨by decide,{1,2,3},by decide,by decide⟩
    apply h.2 6 _ six
    apply Nat.mem_properDivisors.mpr
    exact ⟨⟨c*d,by ring⟩,by nlinarith [Nat.mul_le_mul (show 4≤c by omega) (show 5≤d by omega)]⟩
  have b10 : b≤10 := by
    by_contra! big
    exact four_ratio (A:=2) (B:=11) (C:=11) (D:=11) le_rfl (by omega) (by omega) (by omega) (by decide) abund (by decide)
  have c22 : c≤22 := by
    by_contra! big
    exact four_ratio (A:=2) (B:=5) (C:=23) (D:=23) le_rfl b5 (by omega) (by omega) (by decide) abund (by decide)
  by_cases c11 : 11≤c
  · have d54 : d≤54 := by
      by_contra! big
      exact four_ratio (A:=2) (B:=5) (C:=11) (D:=55) le_rfl b5 c11 (by omega) (by decide) abund (by decide)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega : b+1≤11))
      (by omega : c+1≤23)) (by omega : d+1≤55)) (by decide)
  · have c7 : c=7 := by
      have h9 : c≠9 := by rintro rfl; norm_num at pc
      rcases oc with ⟨w,hw⟩;omega
    subst c
    have b_eq : b=5 := by rcases ob with ⟨v,hv⟩;omega
    subst b
    have dd := OMA.Semiperfect.prime_le_sigma_of_primitive (m:=70) (e:=1) (by decide) pd (by decide) (by simpa using h)
    have value : sigma 1 70 = 144 := by decide +kernel
    rw [value] at dd
    omega

/-- The bound also holds with four distinct prime factors if each occurs once. -/
theorem squarefree_four {n : ℕ} (hn : PrimitivePseudoperfect n) (hsquare : Squarefree n)
    (hf : n.primeFactors.card ≤ 4) : sigma 1 n < 2^n.divisors.card := by
  classical
  by_cases few : n.primeFactors.card≤3
  · exact three_prime_factors hn few
  have size : n.primeFactors.card=4 := by omega
  let s := n.primeFactors
  let P := s.orderEmbOfFin size
  have prod (f : ℕ → ℕ) : (∏ p ∈ s, f p) = ∏ i : Fin 4,f (P i) := by
    conv_lhs => rw [← s.map_orderEmbOfFin_univ size]
    simp only [Finset.prod_map]
    rfl
  have pmem (i : Fin 4) : P i ∈ n.primeFactors := s.orderEmbOfFin_mem size i
  have hp i := Nat.prime_of_mem_primeFactors (pmem i)
  have one (p : ℕ) (h : p∈s) : n.factorization p=1 := Nat.factorization_eq_one_of_squarefree hsquare
    (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  have nprod : n=P 0*P 1*P 2*P 3 := by
    have eq := (Nat.prod_primeFactors_of_squarefree hsquare).symm.trans (prod id)
    simpa [Fin.prod_univ_succ,Nat.mul_assoc] using eq
  have sig : sigma 1 n=(P 0+1)*(P 1+1)*(P 2+1)*(P 3+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.1.1.ne']
    calc
      _ = ∏ p ∈ s,(p+1) := Finset.prod_congr rfl fun p h => by simp [one p h,Finset.sum_range_succ,Nat.add_comm]
      _ = _ := by simpa [Fin.prod_univ_succ,Nat.mul_assoc] using prod (·+1)
  have card : n.divisors.card=16 := by
    rw [Nat.card_divisors hn.1.1.ne']
    calc
      _ = ∏ _p ∈ s,(2:ℕ) := Finset.prod_congr rfl fun p h => by rw [one p h]
      _ = _ := by simp [s,size]
  have res := numeric_four (hp 0) (hp 1) (hp 2) (hp 3)
    (P.strictMono (show (0:Fin 4)<1 by decide)) (P.strictMono (show (1:Fin 4)<2 by decide))
    (P.strictMono (show (2:Fin 4)<3 by decide)) (nprod ▸ hn) (by
      calc
        _ = 2*n := congrArg (2*·) nprod.symm
        _ ≤ _ := (abundant hn.1).trans_eq sig)
  rw [sig,card]
  exact lt_of_lt_of_le res (by decide)
end OMA.PrimitiveCofactor

namespace OMA.PrimitiveCofactor
open Finset Nat ArithmeticFunction OMA.S_mo_145144

/-- A squarefree tail whose least prime is at least x has divisor-sum ratio
at most (1+1/x)^h where h counts its primes. -/
private lemma squarefree_cap {D S k x : ℕ} (hk : 0 < k)
    (mass : D*k ≤ S*sigma 1 k) (sqk : Squarefree k)
    (minBound : x≤k.minFac) :
    D*x^k.primeFactors.card ≤ S*(x+1)^k.primeFactors.card := by
  classical
  let s := k.primeFactors
  have one (p : ℕ) (hp : p∈s) : k.factorization p=1 := Nat.factorization_eq_one_of_squarefree sqk
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have sig : sigma 1 k=∏ p ∈ s,(p+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    apply Finset.prod_congr (s₁:=k.primeFactors) (s₂:=s) rfl
    intro p hp
    rw [one p hp]
    simp [Finset.sum_range_succ,Nat.add_comm]
  have bound : ∏ p ∈ s,(x*(p+1)) ≤ ∏ p ∈ s,((x+1)*p) := by
    apply Finset.prod_le_prod'
    intro p hp
    have v := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
    nlinarith
  have prodK : (∏ q ∈ s,q) = k := Nat.prod_primeFactors_of_squarefree sqk
  have bounded : x^s.card*sigma 1 k ≤ (x+1)^s.card*k := calc
    _ = ∏ q ∈ s, x*(q+1) := by rw [Finset.prod_mul_distrib,Finset.prod_const,← sig]
    _ ≤ _ := bound
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const,prodK]
  apply Nat.le_of_mul_le_mul_right (c:=k) _ hk
  calc
    _ = x^k.primeFactors.card*(D*k) := by ring
    _ ≤ x^k.primeFactors.card*(S*sigma 1 k) := Nat.mul_le_mul_left _ mass
    _ = S*(x^k.primeFactors.card*sigma 1 k) := by ring
    _ ≤ S*((x+1)^k.primeFactors.card*k) := Nat.mul_le_mul_left _ bounded
    _ = _ := by ring

/-- Return an upper bound candidate by bisection. The certificate checks the
endpoint independently, so correctness is independent of the search heuristic. -/
private def searchCap (D S h : ℕ) : ℕ :=
  let bound := h*(S+1)
  let rec bisect (low high : ℕ) : ℕ → ℕ
    | 0 => high
    | fuel+1 =>
      if high≤low then high else
      let mid := (low+high)/2
      if S*(mid+2)^h < D*(mid+1)^h then bisect low mid fuel
      else bisect (mid+1) high fuel
  bisect 0 bound (bound.log2+2)

/-- A Boolean certificate. Each branch either proves an explicit inequality or
recurses on every possible value of the next prime. -/
def sqCert (m S T D lo : ℕ) : ℕ → Bool
  | 0 => decide (S<T)
  | h+1 =>
    if 6∣m ∨ (h+2)*(S+1)≤T ∨ (h=0 ∧ S<T) ∨ S*(lo+1)^(h+1)<D*lo^(h+1) then true else
    let B := min ((h+1)*(S+1)) (searchCap D S (h+1))
    decide (B=(h+1)*(S+1) ∨ S*(B+2)^(h+1)<D*(B+1)^(h+1)) &&
      (decide ((h=0 ∧ S*(B+1)<T*T) ∨ (h+1)*(S*(B+1)+1)≤T*T) ||
      (List.range' lo (B+1-lo)).all fun p =>
        if p.Prime then sqCert (m*p) (S*(p+1)) (T*T) (max (D*p) (S*(p+1)+1)) (p+1) h else true)
termination_by h => h

theorem sqCert_sound {h m k D lo : ℕ} (hm : 0 < m) (hk : 0 < k) (cop : m.Coprime k)
    (prim : PrimitivePseudoperfect (m*k)) (big : 6 < m*k) (sqk : Squarefree k)
    (len : k.primeFactors.card=h) (lower : k≠1 → lo≤k.minFac)
    (mass : k≠1 → D*k ≤ sigma 1 m*sigma 1 k)
    (check : sqCert m (sigma 1 m) (2^m.divisors.card) D lo h=true) :
    sigma 1 (m*k)<2^(m*k).divisors.card := by
  classical
  induction h generalizing m k D lo with
  | zero =>
    have k1 : k=1 := by
      by_contra ne
      have mem := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,Nat.minFac_dvd k,hk.ne'⟩
      have pos := Finset.card_pos.mpr ⟨_,mem⟩
      omega
    subst k; simpa [sqCert] using check
  | succ h ih =>
    have ne : k≠1 := by rintro rfl; simp at len
    have k1 : 1<k := by omega
    let p := k.minFac
    let l := k/p
    have hp : p.Prime := Nat.minFac_prime ne
    have fac : p*l=k := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have lpos : 0<l := Nat.div_pos (Nat.le_of_dvd hk (Nat.minFac_dvd _)) hp.pos
    have copl : p.Coprime l := by
      have e := Nat.factorization_eq_one_of_squarefree sqk hp (Nat.minFac_dvd _)
      have v := Nat.coprime_ordCompl (n:=k) hp hk.ne'
      change p.Coprime (k/p^(k.factorization p)) at v
      simpa [e,l] using v
    have noP : p ∉ l.primeFactors := fun v => (hp.coprime_iff_not_dvd.mp copl) (Nat.dvd_of_mem_primeFactors v)
    have lenl : l.primeFactors.card=h := by
      rw [← fac,Nat.primeFactors_mul hp.ne_zero lpos.ne',hp.primeFactors] at len
      simpa [noP] using len
    have cp := cop
    rw [← fac,Nat.coprime_mul_iff_right] at cp
    have eq : m*p*l=m*k := by rw [Nat.mul_assoc,fac]
    have sm : sigma 1 (m*p)=sigma 1 m*(p+1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cp.1]
      have pv := sigma_one_apply_prime_pow hp (i:=1)
      simp [Finset.sum_range_succ] at pv
      simp [pv,Nat.add_comm]
    have tm : 2^(m*p).divisors.card = 2^m.divisors.card*2^m.divisors.card := by
      have pv : sigma 0 p=2 := by simpa only [pow_one] using sigma_zero_apply_prime_pow hp (i:=1)
      rw [← sigma_zero_apply,isMultiplicative_sigma.map_mul_of_coprime cp.1,pv,sigma_zero_apply,pow_mul,pow_two]
    have cap {x : ℕ} (hx : x≤p) : D*x^(h+1) ≤ sigma 1 m*(x+1)^(h+1) := by
      simpa [len] using squarefree_cap hk (mass ne) sqk hx
    let S := sigma 1 m
    let T := 2^m.divisors.card
    change sqCert m S T D lo (h+1)=true at check
    rw [sqCert] at check
    split at check
    next cases =>
      rcases cases with six | slack | ⟨last,good⟩ | impossible
      · have sixP : OMA.S_mo_145144.Pseudoperfect 6 := ⟨by decide,{1,2,3},by decide,by decide⟩
        exact False.elim (prim.2 6 (Nat.mem_properDivisors.mpr ⟨six.trans (dvd_mul_right m k),big⟩) sixP)
      · apply prefix_certificate _ _ hm hk cop prim
        simpa [len,Nat.add_assoc] using slack
      · subst h
        have l1 : l=1 := by
          by_contra v
          have mem := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime v,Nat.minFac_dvd l,lpos.ne'⟩
          have pos := Finset.card_pos.mpr ⟨_,mem⟩
          omega
        have pk : p=k := by simpa [l1] using fac
        have hprim : PrimitivePseudoperfect (m*p^1) := by simpa [pk] using prim
        simpa [pk] using good_cofactor hm hp (e:=1) (by decide) cp.1 hprim good
      · exact False.elim ((cap (lower ne)).not_gt impossible)
    next _ =>
      let B := min ((h+1)*(S+1)) (searchCap D S (h+1))
      have splitc := Bool.and_eq_true_iff.mp check
      have boundB : B=(h+1)*(S+1) ∨ S*(B+2)^(h+1)<D*(B+1)^(h+1) := of_decide_eq_true splitc.1
      have pmax : p≤B := by
        rcases boundB with same | smal
        · rw [same,← len];exact rough_part hm k1 cop prim
        · by_contra! high
          exact (cap (show B+1≤p by omega)).not_gt smal
      have pmem : p ∈ List.range' lo (B+1-lo) := by
        rw [List.mem_range'_1]
        have := lower ne
        change lo≤p at this
        omega
      have nextp (lne:l≠1) : p+1≤l.minFac := by
        have q := Nat.minFac_prime lne
        have dv := Nat.minFac_dvd l
        have lk : l∣k := fac ▸ dvd_mul_left l p
        have le : p≤l.minFac := Nat.minFac_le_of_dvd q.two_le (dv.trans lk)
        have neq : l.minFac≠p := by intro same; apply noP; rw [←same];exact Nat.mem_primeFactors.mpr ⟨q,dv,lpos.ne'⟩
        omega
      have divl : l∣k := fac ▸ dvd_mul_left l p
      have nextMass (lne:l≠1) : max (D*p) (sigma 1 (m*p)+1)*l ≤ sigma 1 (m*p)*sigma 1 l := by
        rw [max_mul_of_nonneg _ _ (Nat.zero_le l)]
        apply max_le
        · have curr := mass ne
          have sigp : sigma 1 p=p+1 := by
            have sp := sigma_one_apply_prime_pow hp (i:=1)
            simpa [Finset.sum_range_succ,Nat.add_comm] using sp
          rw [← fac,isMultiplicative_sigma.map_mul_of_coprime copl,sigp] at curr
          simpa [sm,Nat.mul_assoc] using curr
        · have cm := cofactor_mass (m:=m*p) (k:=l) (Nat.mul_pos hm hp.pos) (by omega)
                (Nat.coprime_mul_iff_left.mpr ⟨cp.2,copl⟩) (eq.symm ▸ prim)
          have lk : l ≤ sigma 1 l := by
            rw [sigma_one_apply]
            exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl l,lpos.ne'⟩)
          rw [Nat.mul_sub] at cm
          have le := Nat.mul_le_mul_left (sigma 1 (m*p)) lk
          rw [Nat.add_mul,one_mul]
          omega
      rcases Bool.or_eq_true_iff.mp splitc.2 with stop | descend
      · have win : (h=0 ∧ S*(B+1)<T*T) ∨ (h+1)*(S*(B+1)+1)≤T*T := of_decide_eq_true stop
        have sl : sigma 1 (m*p) ≤ S*(B+1) := by
          rw [sm];exact Nat.mul_le_mul_left _ (by omega)
        rcases win with ⟨last,win⟩ | win
        · subst h
          have l1 : l=1 := by
            by_contra v
            have mem := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime v,Nat.minFac_dvd l,lpos.ne'⟩
            have pos := Finset.card_pos.mpr ⟨_,mem⟩
            omega
          have same : m*p=m*k := by simpa [l1] using eq
          rw [← same,tm]
          exact lt_of_le_of_lt sl win
        · rw [←eq]
          apply prefix_certificate _ _ (Nat.mul_pos hm hp.pos) lpos (Nat.coprime_mul_iff_left.mpr ⟨cp.2,copl⟩) (eq.symm ▸ prim)
          rw [lenl,tm]
          exact (Nat.mul_le_mul_left (h+1) (Nat.add_le_add_right sl 1)).trans win
      · have sub := List.all_eq_true.mp descend p pmem
        simp only [hp,if_pos] at sub
        rw [← sm,← tm] at sub
        exact eq ▸ ih (by have := hp.pos; positivity) lpos (Nat.coprime_mul_iff_left.mpr ⟨cp.2,copl⟩)
          (eq.symm ▸ prim) (eq.symm ▸ big) (sqk.squarefree_of_dvd divl) lenl nextp nextMass sub

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem up_to_seven : ∀ i : Fin 8, sqCert 1 1 2 2 2 i.val=true := by decide +kernel

/-- Every squarefree primitive pseudoperfect number with
at most seven distinct primes satisfies the strict divisor-sum bound. -/
theorem squarefree_seven {n : ℕ} (prim : PrimitivePseudoperfect n) (hsq : Squarefree n)
    (few : n.primeFactors.card≤7) : sigma 1 n<2^n.divisors.card := by
  by_cases big : 6<n
  · have chk := up_to_seven ⟨n.primeFactors.card,by omega⟩
    have b := sqCert_sound (m:=1) (k:=n) (lo:=2) (h:=n.primeFactors.card)
      (by decide) prim.1.1 (by simp) (by simpa using prim) (by simpa using big) hsq rfl
      (fun ne => (Nat.minFac_prime ne).two_le) (D:=2) (fun _ => by simpa using abundant prim.1) (by simpa using chk)
    simpa using b
  · have upper : n≤6 := by omega
    have ab := abundant prim.1
    interval_cases n <;> first | decide +kernel | (exfalso; revert ab; decide +kernel)

end OMA.PrimitiveCofactor

namespace OMA.PrimitiveCofactor
open Nat ArithmeticFunction OMA.S_mo_145144
theorem squarefree_five {n : ℕ} (prim : PrimitivePseudoperfect n) (hsq : Squarefree n)
    (few : n.primeFactors.card ≤ 5) : sigma 1 n < 2^n.divisors.card :=
  squarefree_seven prim hsq (by omega)
end OMA.PrimitiveCofactor
