module

public import UniqueCFT.Lattice.GermJoin.Split
public import UniqueCFT.Lattice.Transfer.Realization

/-! The two panel records and the record outside their union generate
the whole plane up to null sets. Only the two boundaries require curve
covers. The statement also applies to half-open rings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy.Kosaki Coupling Set Metric QFTModel.Ising3D
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {K U : Set ℂ}

private theorem off_edge {x : ℂ} (h : x ∉ frontier K) (hx : x ∈ K) :
    ∃ d : ℝ, 0 < d ∧ ball x d ⊆ K := by
  have hi : x ∈ interior K := by_contra fun hn => h ⟨subset_closure hx,hn⟩
  exact Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)

include r

theorem joined (hK : CurveCover (frontier K)) (hU : CurveCover (frontier U)) :
    lpMeas ℝ ℝ globalGerm 2 μ.toMeasure ≤
      lpMeas ℝ ℝ (localGerm K ⊔ localGerm U ⊔ localGerm (K ∪ U)ᶜ) 2 μ.toMeasure := by
  have ha : CurveCover (frontier (univ : Set ℂ)) := by
    rw [frontier_univ]
    exact CurveCover.empty
  apply locallyGenerated (ν := ν) r.limit
    ⟨_,sup_le (sup_le (localGerm_le _) (localGerm_le _)) (localGerm_le _)⟩ ha (hK.union hU)
  intro x hx
  by_cases hk : x ∈ K
  · obtain ⟨d,hd,he⟩ := off_edge (fun h => hx.2 (.inl h)) hk
    exact ⟨d,hd,le_sup_of_le_left (le_sup_of_le_left (localGerm_mono he))⟩
  by_cases hu : x ∈ U
  · obtain ⟨d,hd,he⟩ := off_edge (fun h => hx.2 (.inr h)) hu
    exact ⟨d,hd,le_sup_of_le_left (le_sup_of_le_right (localGerm_mono he))⟩
  have hn : x ∉ frontier (K ∪ U)ᶜ := by
    rw [frontier_compl]
    intro h
    exact hx.2 ((union_subset_union inter_subset_left inter_subset_right)
      (frontier_union_subset _ _ h))
  obtain ⟨d,hd,he⟩ := off_edge hn (fun h => h.elim hk hu)
  exact ⟨d,hd,le_sup_of_le_right (localGerm_mono he)⟩

theorem pair_joined (hK : CurveCover (frontier K)) (hU : CurveCover (frontier U)) :
    lpMeas ℝ ℝ (localGerm (K ∪ U)) 2 μ.toMeasure =
      lpMeas ℝ ℝ (localGerm K ⊔ localGerm U) 2 μ.toMeasure := by
  have ha : CurveCover (frontier (K ∪ U)) :=
    (hK.union hU).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
  refine le_antisymm ?_ (lpMeas_mono _ (sup_le (localGerm_mono subset_union_left)
    (localGerm_mono subset_union_right)))
  apply locallyGenerated (ν := ν) r.limit ⟨_,sup_le (localGerm_le _) (localGerm_le _)⟩
    ha (hK.union hU)
  intro x hx
  rcases interior_subset hx.1 with hk|hu
  · obtain ⟨d,hd,he⟩ := off_edge (fun h => hx.2 (.inl h)) hk
    exact ⟨d,hd,le_sup_of_le_left (localGerm_mono he)⟩
  · obtain ⟨d,hd,he⟩ := off_edge (fun h => hx.2 (.inr h)) hu
    exact ⟨d,hd,le_sup_of_le_right (localGerm_mono he)⟩

end UniqueCFT.StripWindow.Interior
end
