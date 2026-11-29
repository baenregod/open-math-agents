import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1

-- Remove the three prime powers at 2, 3 and 5. The remaining components
-- determine the binary exponent and a finite divisor-pair test for completion.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1

open scoped Classical

private theorem factor_iff (u v x y : ℤ) (h : u < v) :
    u*(x+1)*(y+1) = v*x*y ↔
    ((v-u)*x-u)*((v-u)*y-u)=u*v := by
  have ident : ((v-u)*x-u)*((v-u)*y-u)-u*v =
      (v-u)*(v*x*y-u*(x+1)*(y+1)) := by ring
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at ident
    linarith
  · intro he
    rw [he, sub_self] at ident
    have hz := mul_eq_zero.mp ident.symm
    rcases hz with h0|h0 <;> linarith

private theorem factors_pos (u v x y : ℤ) (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (h : u*(x+1)*(y+1)=v*x*y) :
    u < v ∧ 0 < (v-u)*x-u ∧ 0 < (v-u)*y-u := by
  have up : 0 < u*(x+y+1) := by positivity
  have e : (v-u)*(x*y)=u*(x+y+1) := by linarith only [show (v-u)*(x*y)-u*(x+y+1)=v*x*y-u*(x+1)*(y+1) by ring, h]
  have ep : 0 < (v-u)*(x*y) := e.symm ▸ up
  have d : 0 < v-u := pos_of_mul_pos_left ep (by positivity)
  have ex : ((v-u)*x-u)*y=u*(x+1) := by nlinarith only [h]
  have ey : ((v-u)*y-u)*x=u*(y+1) := by nlinarith only [h]
  exact ⟨by omega, pos_of_mul_pos_left (ex.symm ▸ (by positivity : 0<u*(x+1))) hy.le,
    pos_of_mul_pos_left (ey.symm ▸ (by positivity : 0<u*(y+1))) hx.le⟩



private theorem v2_of_mod4 (m : ℕ) (h : m%4=2) : padicValNat 2 m = 1 := by
  have h2 : 2 ∣ m := by omega
  have h4 : ¬4 ∣ m := by omega
  have hm : m ≠ 0 := by omega
  have a := (padicValNat_dvd_iff_le (p:=2) (n:=1) hm).mp (by simpa using h2)
  have b : ¬ 2 ≤ padicValNat 2 m := fun he => h4 ((padicValNat_dvd_iff_le (p:=2) (n:=2) hm).mpr he)
  omega
private theorem v2_of_mod8 (m : ℕ) (h : m%8=4) : padicValNat 2 m = 2 := by
  have h4 : 4 ∣ m := by omega
  have h8 : ¬8 ∣ m := by omega
  have hm : m ≠ 0 := by omega
  have a := (padicValNat_dvd_iff_le (p:=2) (n:=2) hm).mp h4
  have b : ¬ 3 ≤ padicValNat 2 m := fun he => h8 ((padicValNat_dvd_iff_le (p:=2) (n:=3) hm).mpr he)
  omega
private theorem three (f : ℕ) : padicValNat 2 (3^f+1) = if f%2=0 then 1 else 2 := by
  have h9 := (show 3^2 ≡ 1 [MOD 8] by decide).pow (f/2)
  have hh : 3^f ≡ 3^(f%2) [MOD 8] := by
    conv_lhs => rw [← Nat.mod_add_div f 2, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (3^(f%2))).mul h9
  by_cases hf : f%2=0
  · simp only [hf,if_true]; rw [hf] at hh
    apply v2_of_mod4; change _%8 = 1 at hh; omega
  · have hf1 : f%2=1 := by omega
    simp only [hf,if_false]; rw [hf1] at hh
    apply v2_of_mod8; change _%8 = 3 at hh; omega
private theorem five (e : ℕ) : padicValNat 2 (5^e+1) = 1 := by
  have hh := (show 5 ≡ 1 [MOD 4] by decide).pow e
  simp only [one_pow] at hh
  change _ % 4 = 1 at hh
  apply v2_of_mod4; omega

private theorem dyadic (a f e X Y : ℕ) (ha : 0<a) (hX : Odd X) (hY : 0<Y)
    (bal : (2^a+1)*(3^f+1)*(5^e+1)*Y=2^(a+1)*3^f*5^e*X) :
    a = padicValNat 2 Y + (if f%2=0 then 1 else 2) := by
  have noX : X ≠ 0 := by obtain ⟨k,hk⟩ := hX; omega
  have oddX : ¬ 2 ∣ X := by obtain ⟨k,hk⟩ := hX; omega
  have sd : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  have os : padicValNat 2 (2^a+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2^a+1)
  have hz3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 3)
  have hz5 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 5)
  have hv := congrArg (padicValNat 2) bal
  simp (disch := positivity) only [padicValNat.mul, padicValNat.pow, padicValNat.self (by decide : 1 < 2), hz3,hz5,os,three,five,padicValNat.eq_zero_of_not_dvd oddX,mul_one,mul_zero,add_zero,zero_add] at hv
  omega

private theorem uniqueSeed (a f e X Y : ℕ) (ha : a%4=2) (hX : Odd X) (hY : 0<Y)
    (bal : (2^a+1)*(3^f+1)*(5^e+1)*Y=2^(a+1)*3^f*5^e*X) :
    (padicValNat 2 Y %4=0 ∧ f%2=1 ∧ a=padicValNat 2 Y + 2) ∨
    (padicValNat 2 Y %4=1 ∧ f%2=0 ∧ a=padicValNat 2 Y + 1) := by
  have hh := dyadic a f e X Y (by omega) hX hY bal
  split at hh <;> omega



def H1 : Prop :=
  ∃ B : ℕ, ∀ (s : Finset ℕ) (E : ℕ → ℕ),
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < E p) →
    let X := ∏ p ∈ s, p ^ E p
    let Y := ∏ p ∈ s, (1 + p ^ E p)
    let b := padicValNat 2 Y
    let K : ℤ := 2 ^ (b + 2)
    let U : ℤ := (K + 1) * Y
    let V : ℤ := 2 * K * X
    b % 4 = 0 → U < V →
    (∃ L R : ℤ, 0 < L ∧ 0 < R ∧ L * R = U * V ∧
      (∃ f : ℕ, 0 < f ∧ f % 2 = 1 ∧ L + U = (V-U) * (3:ℤ)^f) ∧
      (∃ e : ℕ, Odd e ∧ R + U = (V-U) * (5:ℤ)^e)) → b ≤ B



def H2 : Prop :=
  ∃ B : ℕ, ∀ (s : Finset ℕ) (E : ℕ → ℕ),
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < E p) →
    let X := ∏ p ∈ s, p ^ E p
    let Y := ∏ p ∈ s, (1 + p ^ E p)
    let b := padicValNat 2 Y
    let K : ℤ := 2 ^ (b + 1)
    let U : ℤ := (K + 1) * Y
    let V : ℤ := 2 * K * X
    b % 4 = 1 → U < V →
    (∃ L R : ℤ, 0 < L ∧ 0 < R ∧ L * R = U * V ∧
      (∃ f : ℕ, 0 < f ∧ f % 2 = 0 ∧ L + U = (V-U) * (3:ℤ)^f) ∧
      (∃ e : ℕ, Odd e ∧ R + U = (V-U) * (5:ℤ)^e)) → b ≤ B



private theorem peel (T : Finset ℕ) (h2 : 2 ∈ T) (h3 : 3 ∈ T) (h5 : 5 ∈ T) (g : ℕ → ℕ) :
    ∏ p ∈ T, g p = g 2 * g 3 * g 5 * ∏ p ∈ ((T.erase 2).erase 3).erase 5, g p := by
  have h3' : 3 ∈ T.erase 2 := Finset.mem_erase.mpr ⟨by decide,h3⟩
  have h5' : 5 ∈ (T.erase 2).erase 3 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,h5⟩⟩
  rw [← Finset.mul_prod_erase T g h2, ← Finset.mul_prod_erase (T.erase 2) g h3', ← Finset.mul_prod_erase ((T.erase 2).erase 3) g h5']; ring

private theorem divisorPair (a f e X Y : ℕ) (hX : 0<X) (hY : 0<Y)
    (bal : (2^a+1)*(3^f+1)*(5^e+1)*Y=2^(a+1)*3^f*5^e*X) :
    let K : ℤ := 2 ^ a
    let U : ℤ := (K+1)*Y
    let V : ℤ := 2*K*X
    U < V ∧ ∃ L R : ℤ, 0<L ∧ 0<R ∧ L*R=U*V ∧
      L+U=(V-U)*3^f ∧ R+U=(V-U)*5^e := by
  dsimp only
  let U : ℤ := ((2:ℤ)^a+1)*Y
  let V : ℤ := 2*(2:ℤ)^a*X
  have he : U*((3:ℤ)^f+1)*((5:ℤ)^e+1)=V*(3:ℤ)^f*(5:ℤ)^e := by
    dsimp [U,V]; have hz := congrArg (fun n : ℕ => (n:ℤ)) bal
    push_cast at hz; rw [pow_succ] at hz; linarith only [hz]
  obtain ⟨hlt,hl,hr⟩ := factors_pos U V (3^f) (5^e) (by dsimp [U]; positivity) (by positivity) (by positivity) he
  exact ⟨hlt,_,_,hl,hr,(factor_iff _ _ _ _ hlt).mp he, by ring, by ring⟩



theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1.H1 := by
  rintro ⟨B1,h1⟩ ⟨B2,h2⟩
  refine ⟨max B1 B2 + 2, ?_⟩
  intro n hn _ hmod ha _ _ h5d he5 h3d _
  dsimp only
  intro _ _ _ _ _ _ _ _
  have hne := hn.2.ne'
  let E := fun p => n.factorization p
  let a := E 2
  have ha' : a = padicValNat 2 n := Nat.factorization_def n (by decide)
  have h2d : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 2) hne).mpr (by change 1 ≤ a; omega)
  have h2m := (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 2),h2d,hne⟩)
  have h5m := (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5d,hne⟩)
  have hx5 : (1+5^E 5) ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]; exact Finset.dvd_prod_of_mem (fun p => 1+p^E p) h5m
  have hn3 : 3 ∣ n := ((show Nat.Prime 3 by decide).dvd_mul.mp (h3d.trans hx5)).resolve_left (by decide)
  have h3m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3),hn3,hne⟩
  have hf : 0 < E 3 := (by decide : Nat.Prime 3).factorization_pos_of_dvd hne hn3
  let s := ((n.primeFactors.erase 2).erase 3).erase 5
  let X := ∏ p ∈ s, p^E p
  let Y := ∏ p ∈ s, (1+p^E p)
  have good : ∀ p ∈ s, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠5 ∧ 0<E p := by
    intro p hp; simp only [s,Finset.mem_erase] at hp
    obtain ⟨h5,h3,h2,hm⟩ := hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨pp,h2,h3,h5,pp.factorization_pos_of_dvd hne pd⟩
  have Xodd : Odd X := by
    apply Finset.prod_induction _ (fun z : ℕ => Odd z) (fun _ _ => Odd.mul) (by decide)
    intro p hp
    have hpodd := (good p hp).1.odd_of_ne_two (good p hp).2.1
    first | exact hpodd.pow | exact hpodd.pow _
  have Ypos : 0 < Y := Finset.prod_pos (fun _ _ => by positivity)
  have Xpos : 0 < X := by obtain ⟨k,hk⟩ := Xodd; omega
  have pe := (peel n.primeFactors h2m h3m h5m (fun p => p^E p)).symm.trans (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hne)
  have ps := (peel n.primeFactors h2m h3m h5m (fun p => 1+p^E p)).symm.trans (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change 2^a*3^E 3*5^E 5*X=n at pe
  change (1+2^a)*(1+3^E 3)*(1+5^E 5)*Y=2*n at ps
  have bal : (2^a+1)*(3^E 3+1)*(5^E 5+1)*Y=2^(a+1)*3^E 3*5^E 5*X := by
    rw [← pe] at ps; rw [pow_succ]; linarith only [ps]
  obtain ⟨hlt,L,R,hL,hR,hlr,hl,hr⟩ := divisorPair a (E 3) (E 5) X Y Xpos Ypos bal
  have branches := uniqueSeed a (E 3) (E 5) X Y (ha' ▸ hmod) Xodd Ypos bal
  rcases branches with ⟨hb,hf2,hab⟩ | ⟨hb,hf2,hab⟩
  · have bound := h1 s E good hb (hab ▸ hlt) ⟨L,R,hL,hR,hab ▸ hlr,⟨E 3,hf,hf2,hab ▸ hl⟩,⟨E 5,he5,hab ▸ hr⟩⟩
    change padicValNat 2 Y ≤ B1 at bound; omega
  · have bound := h2 s E good hb (hab ▸ hlt) ⟨L,R,hL,hR,hab ▸ hlr,⟨E 3,hf,hf2,hab ▸ hl⟩,⟨E 5,he5,hab ▸ hr⟩⟩
    change padicValNat 2 Y ≤ B2 at bound; omega


end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1_H1_R1
