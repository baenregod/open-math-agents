import SquareCoreSieve
import Mathlib.Tactic

open scoped BigOperators Nat

/-!
# Excluding exponents congruent to 3 modulo 6

The finite coverage for 5 ≤ p < 2100 is proved inside Lean. Twenty-one
short blocks validate paths to 3 for the 154 primes that are 1 modulo 3.
The 69 distinct intermediate prime values are each proved prime once.
The other residue class uses 9 ∣ p³+1. The final theorem requires only
the mathematical balance, primality, and the stated range.
-/

namespace CoreNormalization

private theorem cert_weight_stop {c p : ℕ} (h : p ≤ 2 ∨ p ∣ c) : leafWeight c p = p := by
  rw [leafWeight, dif_pos h]


private theorem cert_weight_step {c p : ℕ} (h : ¬(p ≤ 2 ∨ p ∣ c)) :
    leafWeight c p = 2*normalize c ((p+1)/2) := by
  rw [leafWeight, dif_neg h, List.attach_map_val]
  rfl


private theorem cert_normalize_mul {c m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    normalize c (m*n) = normalize c m * normalize c n := by
  simpa [normalize] using ((Nat.perm_primeFactorsList_mul hm hn).map (leafWeight c)).prod_eq


private theorem cert_normalize_prime {c p : ℕ} (hp : p.Prime) : normalize c p = leafWeight c p := by
  simp [normalize,Nat.primeFactorsList_prime hp]


private theorem cert_odd_half {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 2*((p+1)/2) = p+1 := by
  obtain ⟨k,h⟩ := hp.odd_of_ne_two h2
  omega


private theorem cert_normalize_two (c : ℕ) : normalize c 2 = 2 :=
  (cert_normalize_prime Nat.prime_two).trans (cert_weight_stop (Or.inl (by decide)))


private theorem cert_normal_shift {c p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hnc : ¬p ∣ c) :
    normalize c (1+p) = normalize c p := by
  have stop : ¬(p ≤ 2 ∨ p ∣ c) := by have := hp.two_le; omega
  have h := cert_odd_half hp h2
  have hm : (p+1)/2 ≠ 0 := by omega
  calc normalize c (1+p) = normalize c (2*((p+1)/2)) := by rw [h,add_comm]
       _ = 2 * normalize c ((p+1)/2) := by rw [cert_normalize_mul (by decide) hm,cert_normalize_two]
       _ = normalize c p := by rw [cert_normalize_prime hp,cert_weight_step stop]

private theorem cert_normalized_divisor {C n : ℕ} (hn : n ≠ 0) (hd : n ∣ C) : normalize C n = n := by
  have same (q : ℕ) (hq : q ∈ n.primeFactorsList) : leafWeight C q = id q :=
    cert_weight_stop (Or.inr ((Nat.dvd_of_mem_primeFactorsList hq).trans hd))
  rw [normalize,List.map_congr_left same,List.map_id,Nat.prod_primeFactorsList hn]


private theorem cert_normalize_dvd {C x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) : normalize C x ∣ normalize C y := by
  obtain ⟨k,rfl⟩ := hd
  rw [cert_normalize_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact dvd_mul_right _ _



private def pool : List ℕ := [5,11,17,19,23,29,37,41,43,53,67,71,73,79,83,89,131,137,139,151,157,163,173,227,229,263,271,281,307,331,367,373,383,431,467,499,503,523,541,547,577,601,607,619,661,691,811,829,967,997,1009,1051,1063,1231,1297,1597,2647,3259,4003,5749,11497,14389,22993,37057,113233,162289,527803,981091,2453923]

private theorem prime_from_pool {q : ℕ} (h : q ∈ pool) : q.Prime := by
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst q <;> norm_num1

/-- A short path to 3. Each entry is checked for primality, divisibility,
and absence from the stops before its shift becomes the next input. -/
def pathToThree (p x : ℕ) : List ℕ → Bool
  | [] => decide (3 ∣ x)
  | q::qs => decide (q ∣ x) && decide (q ≠ 2 ∧ q ≠ 3 ∧ q ≠ p ∧ q ∈ pool) && pathToThree p (q+1) qs

private theorem path_sound {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) (L : List ℕ) (h : pathToThree p x L = true) :
    3 ∣ normalize (p*3) x := by
  induction L generalizing x with
  | nil =>
    have hd : 3 ∣ x := of_decide_eq_true h
    have hh := cert_normalize_dvd (C:=p*3) hx hd
    rwa [cert_normalized_divisor (by decide : (3:ℕ) ≠ 0) (dvd_mul_left 3 p)] at hh
  | cons q qs ih =>
    simp only [pathToThree,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hd,h2,h3,hp',mem⟩,tail⟩ := h
    have hq := prime_from_pool mem
    have nc : ¬q ∣ p*3 := by
      rintro d
      rcases hq.dvd_mul.mp d with a | b
      · exact hp' ((Nat.prime_dvd_prime_iff_eq hq hp).mp a)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp b)
    have step := ih (x:=q+1) (by positivity) tail
    rw [add_comm, cert_normal_shift hq h2 nc] at step
    exact step.trans (cert_normalize_dvd hx hd)

/-- Short certificates for the primes 1 modulo 3 in the interval. -/
def cubicPath (p : ℕ) : List ℕ :=
  (if p ≤ 937 then (if p ≤ 409 then (if p ≤ 181 then (if p ≤ 73 then (if p ≤ 31 then (if p ≤ 13 then (if p ≤ 7 then [43,11] else [157,79,5]) else (if p ≤ 19 then [5] else [19,5])) else (if p ≤ 43 then (if p ≤ 37 then [19,5] else [11]) else (if p ≤ 61 then [523,131] else (if p ≤ 67 then [17] else [37,19,5])))) else (if p ≤ 127 then (if p ≤ 97 then (if p ≤ 79 then [5] else [67,17]) else (if p ≤ 103 then [19,5] else (if p ≤ 109 then [5] else [1231,11]))) else (if p ≤ 151 then (if p ≤ 139 then [5] else [19,5]) else (if p ≤ 157 then [79,5] else (if p ≤ 163 then [41] else [1051,263]))))) else (if p ≤ 283 then (if p ≤ 223 then (if p ≤ 199 then (if p ≤ 193 then [37057,2647,331,83] else [5]) else (if p ≤ 211 then [53] else [1597,17])) else (if p ≤ 241 then (if p ≤ 229 then [5] else [11]) else (if p ≤ 271 then [17] else (if p ≤ 277 then [139,5] else [71])))) else (if p ≤ 349 then (if p ≤ 313 then (if p ≤ 307 then [11] else [157,79,5]) else (if p ≤ 331 then [19,5] else (if p ≤ 337 then [113233,11] else [5]))) else (if p ≤ 373 then (if p ≤ 367 then [23] else [11]) else (if p ≤ 379 then [5] else (if p ≤ 397 then [37,19,5] else [5])))))) else (if p ≤ 661 then (if p ≤ 541 then (if p ≤ 457 then (if p ≤ 433 then (if p ≤ 421 then [151,19,5] else [14389,5]) else (if p ≤ 439 then [5] else [229,5])) else (if p ≤ 487 then (if p ≤ 463 then [29] else [19,5]) else (if p ≤ 499 then [5] else (if p ≤ 523 then [43,11] else [271,17])))) else (if p ≤ 607 then (if p ≤ 571 then (if p ≤ 547 then [137] else [11]) else (if p ≤ 577 then [17] else (if p ≤ 601 then [19,5] else [19,5]))) else (if p ≤ 619 then (if p ≤ 613 then [307,11] else [5]) else (if p ≤ 631 then [79,5] else (if p ≤ 643 then [23] else [331,83]))))) else (if p ≤ 787 then (if p ≤ 733 then (if p ≤ 691 then (if p ≤ 673 then [19,5] else [173]) else (if p ≤ 709 then [5] else (if p ≤ 727 then [527803,23] else [367,23]))) else (if p ≤ 751 then (if p ≤ 739 then [5] else [37,19,5]) else (if p ≤ 757 then [163,41] else (if p ≤ 769 then [5] else [19,5])))) else (if p ≤ 859 then (if p ≤ 823 then (if p ≤ 811 then [29] else [4003,11]) else (if p ≤ 829 then [5] else (if p ≤ 853 then [3259,5] else [5]))) else (if p ≤ 883 then (if p ≤ 877 then [139,5] else [17]) else (if p ≤ 907 then [227] else (if p ≤ 919 then [5] else [67,17]))))))) else (if p ≤ 1489 then (if p ≤ 1213 then (if p ≤ 1063 then (if p ≤ 1009 then (if p ≤ 991 then (if p ≤ 967 then [11] else [981091,37,19,5]) else (if p ≤ 997 then [499,5] else [5])) else (if p ≤ 1033 then (if p ≤ 1021 then [73,37,19,5] else [11]) else (if p ≤ 1039 then [5] else (if p ≤ 1051 then [79,5] else [19,5])))) else (if p ≤ 1123 then (if p ≤ 1087 then (if p ≤ 1069 then [5] else [17]) else (if p ≤ 1093 then [547,137] else (if p ≤ 1117 then [43,11] else [281]))) else (if p ≤ 1153 then (if p ≤ 1129 then [5] else [577,17]) else (if p ≤ 1171 then [19,5] else (if p ≤ 1201 then [601,43,11] else [607,19,5]))))) else (if p ≤ 1327 then (if p ≤ 1279 then (if p ≤ 1237 then (if p ≤ 1231 then [11] else [619,5]) else (if p ≤ 1249 then [5] else [5])) else (if p ≤ 1297 then (if p ≤ 1291 then [17] else [11]) else (if p ≤ 1303 then [67,17] else (if p ≤ 1321 then [661,331,83] else [43,11])))) else (if p ≤ 1447 then (if p ≤ 1399 then (if p ≤ 1381 then [691,173] else [5]) else (if p ≤ 1423 then [89] else (if p ≤ 1429 then [5] else [22993,11497,5749,5]))) else (if p ≤ 1459 then (if p ≤ 1453 then [162289,5] else [5]) else (if p ≤ 1471 then [19,5] else (if p ≤ 1483 then [53] else [5])))))) else (if p ≤ 1759 then (if p ≤ 1627 then (if p ≤ 1567 then (if p ≤ 1543 then (if p ≤ 1531 then [383] else [151,19,5]) else (if p ≤ 1549 then [5] else [2453923,11])) else (if p ≤ 1597 then (if p ≤ 1579 then [5] else [17]) else (if p ≤ 1609 then [5] else (if p ≤ 1621 then [811,29] else [11])))) else (if p ≤ 1699 then (if p ≤ 1663 then (if p ≤ 1657 then [829,5] else [1297,11]) else (if p ≤ 1669 then [5] else (if p ≤ 1693 then [11] else [5]))) else (if p ≤ 1741 then (if p ≤ 1723 then [431] else [19,5]) else (if p ≤ 1747 then [19,5] else (if p ≤ 1753 then [541,271,17] else [5]))))) else (if p ≤ 1933 then (if p ≤ 1831 then (if p ≤ 1783 then (if p ≤ 1777 then [373,11] else [1063,19,5]) else (if p ≤ 1789 then [5] else (if p ≤ 1801 then [17] else [229,5]))) else (if p ≤ 1867 then (if p ≤ 1861 then [19,5] else [467]) else (if p ≤ 1873 then [79,5] else (if p ≤ 1879 then [5] else [967,11])))) else (if p ≤ 2011 then (if p ≤ 1987 then (if p ≤ 1951 then [37,19,5] else [71]) else (if p ≤ 1993 then [997,499,5] else (if p ≤ 1999 then [5] else [503]))) else (if p ≤ 2029 then (if p ≤ 2017 then [1009,5] else [5]) else (if p ≤ 2053 then [73,37,19,5] else (if p ≤ 2083 then [19,5] else [5]))))))))

def certificateCheck (p : ℕ) : Bool :=
  if 5 ≤ p ∧ p%3 = 1 ∧ p.Prime then pathToThree p (p^3+1) (cubicPath p) else true
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_0 : ((List.range' 0 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_100 : ((List.range' 100 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_200 : ((List.range' 200 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_300 : ((List.range' 300 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_400 : ((List.range' 400 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_500 : ((List.range' 500 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_600 : ((List.range' 600 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_700 : ((List.range' 700 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_800 : ((List.range' 800 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_900 : ((List.range' 900 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1000 : ((List.range' 1000 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1100 : ((List.range' 1100 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1200 : ((List.range' 1200 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1300 : ((List.range' 1300 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1400 : ((List.range' 1400 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1500 : ((List.range' 1500 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1600 : ((List.range' 1600 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1700 : ((List.range' 1700 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1800 : ((List.range' 1800 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_1900 : ((List.range' 1900 100).all certificateCheck) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem check_2000 : ((List.range' 2000 100).all certificateCheck) = true := by decide +kernel

private theorem block_mem {p lo : ℕ} (h : (List.range' lo 100).all certificateCheck = true)
    (a : lo ≤ p) (b : p < lo+100) : certificateCheck p = true := by
  apply List.all_eq_true.mp h p
  rw [List.mem_range']
  refine ⟨p-lo, by omega, ?_⟩
  omega

private theorem cover {p : ℕ} (hb : p < 2100) : certificateCheck p = true := by
  by_cases h0 : p < 100
  · exact block_mem check_0 (by omega) (by omega)
  by_cases h100 : p < 200
  · exact block_mem check_100 (by omega) (by omega)
  by_cases h200 : p < 300
  · exact block_mem check_200 (by omega) (by omega)
  by_cases h300 : p < 400
  · exact block_mem check_300 (by omega) (by omega)
  by_cases h400 : p < 500
  · exact block_mem check_400 (by omega) (by omega)
  by_cases h500 : p < 600
  · exact block_mem check_500 (by omega) (by omega)
  by_cases h600 : p < 700
  · exact block_mem check_600 (by omega) (by omega)
  by_cases h700 : p < 800
  · exact block_mem check_700 (by omega) (by omega)
  by_cases h800 : p < 900
  · exact block_mem check_800 (by omega) (by omega)
  by_cases h900 : p < 1000
  · exact block_mem check_900 (by omega) (by omega)
  by_cases h1000 : p < 1100
  · exact block_mem check_1000 (by omega) (by omega)
  by_cases h1100 : p < 1200
  · exact block_mem check_1100 (by omega) (by omega)
  by_cases h1200 : p < 1300
  · exact block_mem check_1200 (by omega) (by omega)
  by_cases h1300 : p < 1400
  · exact block_mem check_1300 (by omega) (by omega)
  by_cases h1400 : p < 1500
  · exact block_mem check_1400 (by omega) (by omega)
  by_cases h1500 : p < 1600
  · exact block_mem check_1500 (by omega) (by omega)
  by_cases h1600 : p < 1700
  · exact block_mem check_1600 (by omega) (by omega)
  by_cases h1700 : p < 1800
  · exact block_mem check_1700 (by omega) (by omega)
  by_cases h1800 : p < 1900
  · exact block_mem check_1800 (by omega) (by omega)
  by_cases h1900 : p < 2000
  · exact block_mem check_1900 (by omega) (by omega)
  exact block_mem check_2000 (by omega) (by omega)

/-- Under the single-repeated-prime balance, every p in the full range used in
PR 41927 has exponent outside the residue class 3 modulo 6. -/
theorem no_cubic_single_core {p a e : ℕ} {S : Finset ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 2100)
    (ha : 0 < a) (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^e)
    (bal : ((2^a+1)*(p^e+1))*(∏ q ∈ S, (1+q)) = (2*(2^a*p^e))*(∏ q ∈ S, q)) :
    e % 6 ≠ 3 := by
  intro hm
  let k := e/3
  have eq : e = 3*k := by dsimp [k]; omega
  have hk : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have he : 0 < e := by omega
  by_cases h1 : p%3 = 1
  · have cert := cover hi
    simp [certificateCheck,lo,h1,hp] at cert
    exact shared_three hp h1 ha he eq hk hs bal (path_sound hp (by positivity) _ cert)
  · have n0 : p%3 ≠ 0 := by
      intro h
      have eqp := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have nine : 9 ∣ p^3+1 := by
      have h := Nat.pow_mod p 3 9
      have h9 : p%9 = 2 ∨ p%9 = 5 ∨ p%9 = 8 := by omega
      rcases h9 with z | z | z <;> rw [z] at h <;> norm_num at h <;> omega
    have fix : normalize (p*3) 3 = 3 := cert_normalized_divisor (by decide) (dvd_mul_left 3 p)
    have hit := cert_normalize_dvd (C:=p*3) (by positivity) nine
    rw [show (9:ℕ) = 3*3 by decide, cert_normalize_mul (by decide) (by decide),fix] at hit
    exact persistent_collision hp Nat.prime_three (by decide) (by omega) he eq hk hs bal hit

end CoreNormalization

#print axioms CoreNormalization.no_cubic_single_core
