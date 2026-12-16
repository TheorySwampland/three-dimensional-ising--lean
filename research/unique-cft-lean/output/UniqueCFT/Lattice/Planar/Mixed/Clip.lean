module

public import UniqueCFT.Lattice.Planar.Mixed.Partition

/-! Fill internal quantum seams and cut a local window out of a
mixed partition. The whole open exterior of that window is assigned
to the opposite quantum side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow

variable {U W V G : Set ℂ} (h : PlanePartition U W V)

theorem away_closure (hu : IsOpen U) (hd : Disjoint U V) :
    Disjoint U (closure V) :=
  disjoint_left.mpr fun _ hz he =>
    closure_minimal (show V ⊆ Uᶜ from disjoint_left.mp hd.symm) hu.isClosed_compl he hz

theorem fill_disjoint (hu : IsOpen U) (hd : Disjoint U V) :
    Disjoint U (interior (closure V)) :=
  (away_closure hu hd).mono_right interior_subset

theorem into_fill (hu : IsOpen U) : U ⊆ interior (closure U) :=
  interior_maximal subset_closure hu

include h

theorem filled : PlanePartition (interior (closure U)) W (interior (closure V)) := by
  have h₁ := fill_disjoint h.center h.left_center.symm
  have h₂ := fill_disjoint h.right h.left_right.symm
  refine ⟨isOpen_interior,h.center,isOpen_interior,h₁.symm,
    fill_disjoint isOpen_interior h₂.symm,fill_disjoint h.center h.center_right,
    h.left_curve.mono (frontier_interior_subset.trans frontier_closure_subset),h.center_curve,
    h.right_curve.mono (frontier_interior_subset.trans frontier_closure_subset),?_⟩
  exact h.seam.mono (compl_subset_compl.mpr
    (union_subset_union (union_subset_union (into_fill h.left) Subset.rfl) (into_fill h.right)))

theorem clip (ho : IsOpen G) (hc : CurveCover (frontier G)) :
    PlanePartition (U ∩ G) (W ∩ G) (V ∪ (closure G)ᶜ) := by
  have hD : Disjoint G (closure G)ᶜ :=
    disjoint_left.mpr fun _ hz he => he (subset_closure hz)
  have he : CurveCover (frontier (closure G)ᶜ) := by
    rw [frontier_compl]
    exact hc.mono frontier_closure_subset
  refine ⟨h.left.inter ho,h.center.inter ho,h.right.union isClosed_closure.isOpen_compl,
    h.left_center.mono inter_subset_left inter_subset_left,
    disjoint_union_right.mpr ⟨h.left_right.mono_left inter_subset_left,hD.mono_left inter_subset_right⟩,
    disjoint_union_right.mpr ⟨h.center_right.mono_left inter_subset_left,hD.mono_left inter_subset_right⟩,
    (h.left_curve.union hc).mono ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)),
    (h.center_curve.union hc).mono ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)),
    (h.right_curve.union he).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)),?_⟩
  apply (h.seam.union hc).mono
  intro z hz
  by_cases hg : z ∈ G
  · left
    rintro ((hu|hw)|hv)
    · exact hz (.inl (.inl ⟨hu,hg⟩))
    · exact hz (.inl (.inr ⟨hw,hg⟩))
    · exact hz (.inr (.inl hv))
  exact .inr ⟨by_contra fun hn => hz (.inr (.inr hn)),fun hm => hg (interior_subset hm)⟩

end UniqueCFT.Entropy.Planar.PlanePartition
end
