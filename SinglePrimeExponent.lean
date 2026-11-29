import SquareCoreSieve

/-!
# Divisibility of the repeated-prime exponent

For 5 ≤ p < 2100 the binary and odd prime-power balances imply
3 ∣ e → 24 ∣ e. The theorem reduces this to three explicit finite lists.
Their complete Lean evaluations are included at the end.
-/


/-- The finite list for an exponent that is an odd multiple of both d and D. -/
def bothLists (d D : ℕ) : List ℕ := (allowedResidues d 2099).filter (fun p => decide (5 ≤ p) && residuePass p D)

theorem exponent24_from_lists {p a e : ℕ} {S : Finset ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p < 2100)
    (ha : 0 < a) (he : 0 < e) (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ p^e)
    (bal : ((2^a+1)*(p^e+1)) * (∏ q ∈ S, (1+q)) = (2*(2^a*p^e)) * (∏ q ∈ S, q))
    (odd3 : allowedResidues 3 2099 = [3]) (even6 : bothLists 2 6 = []) (even12 : bothLists 4 12 = []) :
    3 ∣ e → 24 ∣ e := by
  intro divides
  have pass {d : ℕ} (h : e % (2*d) = d) (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12) : p ∈ allowedResidues d 2099 := by
    have hk : Odd (e/d) := by rw [Nat.odd_iff]; rcases hd with rfl|rfl|rfl|rfl|rfl <;> omega
    have eq : e = d*(e/d) := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> omega
    exact residue_sound hp (by omega) (by omega) ha he eq hk hs bal
  have excludePair {d D : ℕ} (h : p ∈ allowedResidues d 2099) (h' : p ∈ allowedResidues D 2099) (empty : bothLists d D = []) : False := by
    obtain ⟨_,available⟩ := List.mem_filter.mp h'
    simp only [Bool.and_eq_true] at available
    have ok : residuePass p D = true := available.2
    have mem : p ∈ bothLists d D := List.mem_filter.mpr ⟨h, by simp [lo,ok]⟩
    simp [empty] at mem
  by_cases o : e%6 = 3
  · have h := pass (d:=3) o (by decide)
    rw [odd3] at h
    simp at h
    omega
  by_cases f : e%12 = 6
  · exact False.elim (excludePair (pass (d:=2) (by omega) (by decide)) (pass (d:=6) f (by decide)) even6)
  by_cases g : e%24 = 12
  · exact False.elim (excludePair (pass (d:=4) (by omega) (by decide)) (pass (d:=12) g (by decide)) even12)
  omega

#eval allowedResidues 3 2099
#eval bothLists 2 6
#eval bothLists 4 12
#print axioms exponent24_from_lists
