module

public import UniqueCFT.Entropy.Kosaki.GermJoint
public import UniqueCFT.Entropy.Transfer.GermField
public import UniqueCFT.Field.Coupling.LocalUnion

/-! A separated union of planar pieces carries exactly the joint
information of the two germs. The upper and lower comparison of
events is needed only at a single positive bulk thickness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory Metric Bornology QFTInfra.Foundation QFTModel.Ising3D
open Entropy.Kosaki

variable {μ : FieldLaw} {U V : Set ℂ}

theorem lpMeas_planeGerm_union {k : ℕ}
    (hd : Disjoint (germNeighborhood U k) (germNeighborhood V k))
    (he : EquivalentPair μ.toMeasure (localField (germNeighborhood U k))
      (localField (germNeighborhood V k))) :
    lpMeas ℝ ℝ (planeGerm (U ∪ V)) 2 μ.toMeasure =
      lpMeas ℝ ℝ (planeGerm U ⊔ planeGerm V) 2 μ.toMeasure := by
  refine le_antisymm ?_ (lpMeas_mono μ.toMeasure
    (sup_le (planeGerm_mono subset_union_left) (planeGerm_mono subset_union_right)))
  let m (j : ℕ) := localField (germNeighborhood U j)
  let l (j : ℕ) := localField (germNeighborhood V j)
  have hm : Antitone m := fun _ _ hij => localField_mono (germNeighborhood_antitone _ hij)
  have hl : Antitone l := fun _ _ hij => localField_mono (germNeighborhood_antitone _ hij)
  refine le_trans ?_ (lpMeas_sup_iInf (fun _ => localField_le _) (fun _ => localField_le _)
    hm hl he).le
  apply le_iInf
  intro j
  have hdis : Disjoint (germNeighborhood U (max k j)) (germNeighborhood V (max k j)) :=
    hd.mono (germNeighborhood_antitone _ (le_max_left ..))
      (germNeighborhood_antitone _ (le_max_left ..))
  have hx : germNeighborhood (U ∪ V) (max k j) =
      germNeighborhood U (max k j) ∪ germNeighborhood V (max k j) := by
    unfold germNeighborhood
    rw [image_union, thickening_union]
  apply lpMeas_mono
  refine le_trans (iInf_le (fun i => localField (germNeighborhood (U ∪ V) i)) (max k j)) ?_
  rw [hx, localField_union (U := germNeighborhood U (max k j))
    (V := germNeighborhood V (max k j)) isOpen_thickening isOpen_thickening hdis]
  exact sup_le_sup (hm (le_max_right _ _)) (hl (le_max_right _ _))

theorem lpMeas_localGerm_union (hU : IsBounded U) (hV : IsBounded V)
    (h : ∃ k : ℕ, Disjoint (germNeighborhood U k) (germNeighborhood V k) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[localField (germNeighborhood U k)] s →
        MeasurableSet[localField (germNeighborhood V k)] t →
        (μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t)) ∧
        (μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t))) :
    lpMeas ℝ ℝ (localGerm (U ∪ V)) 2 μ.toMeasure =
      lpMeas ℝ ℝ (localGerm U ⊔ localGerm V) 2 μ.toMeasure := by
  obtain ⟨k, hd, C, hc, ho⟩ := h
  rw [localGerm_eq (hU.union hV), localGerm_eq hU, localGerm_eq hV]
  exact lpMeas_planeGerm_union hd (equivalentPair_of_odds
    (localField_le _) (localField_le _) hc ho)

end UniqueCFT.Coupling
end
