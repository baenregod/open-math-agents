import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Greedy coloring of the linear-forest case proposed by @dogaozden.
open OMA.S_opg_coloring_the_union_of_degenerate_graphs

namespace OMA.LinearForestColoring

lemma color_subset {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hd : IsDegenerate G k) (S : Finset V) :
    ∃ f : V → Fin (k + 1), ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v, hv, hdeg⟩ := hd S h
      obtain ⟨f, hf⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      let used := (S.filter (fun w => G.Adj v w)).image f
      have hlt : used.card < Fintype.card (Fin (k + 1)) := by
        simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (Finset.card_image_le.trans hdeg)
      have free : ∃ c : Fin (k + 1), c ∉ used := by
        by_contra! hall
        have eq : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        simpa [eq] using hlt
      obtain ⟨c, hc⟩ := free
      have avoid : ∀ w ∈ S, G.Adj v w → c ≠ f w := by
        intro w hw hAdj heq
        apply hc
        rw [heq]
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hw, hAdj⟩)
      refine ⟨Function.update f v c, ?_⟩
      intro x hx y hy hxy
      by_cases h1 : x = v
      · subst x
        simpa [Function.update, Ne.symm (G.ne_of_adj hxy)] using avoid y hy hxy
      · by_cases h2 : y = v
        · subst y
          simpa [Function.update, h1] using (avoid x hx hxy.symm).symm
        · simpa [Function.update, h1, h2] using hf x (Finset.mem_erase.mpr ⟨h1, hx⟩) y (Finset.mem_erase.mpr ⟨h2, hy⟩) hxy
    · exact ⟨fun _ => 0, fun x hx => (h ⟨x, hx⟩).elim⟩

end OMA.LinearForestColoring

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ A B _ _ _ hd hA
  classical
  have unionDeg : IsDegenerate (A ⊔ B) 4 := by
    intro S hS
    obtain ⟨v, hv, hB⟩ := hd S hS
    refine ⟨v, hv, ?_⟩
    have hsub : (S.filter fun w => (A ⊔ B).Adj v w) ⊆
        (Finset.univ.filter fun w => A.Adj v w) ∪ (S.filter fun w => B.Adj v w) := by
      intro w hw
      obtain ⟨hwS, ha | hb⟩ := Finset.mem_filter.mp hw
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hb⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (hA v) hB))
  obtain ⟨f, hf⟩ := OMA.LinearForestColoring.color_subset (A ⊔ B) 4 unionDeg Finset.univ
  exact ⟨⟨f, fun {x y} h => hf x (Finset.mem_univ _) y (Finset.mem_univ _) h⟩⟩
