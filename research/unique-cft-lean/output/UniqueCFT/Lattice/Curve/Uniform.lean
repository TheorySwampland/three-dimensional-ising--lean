module

public import UniqueCFT.Lattice.Curve.Bound
public import UniqueCFT.Lattice.PlaneMixedBound

/-! The infinite-volume plane bound applies in physical coordinates.
Its threshold depends only on the two windows, so the orientation may
vary with every mesh and the estimate may be averaged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep StripWindow Filter Metric Set QFTModel.Ising3D

theorem pair_uniform (ν : CriticalState) {U V : Set ℂ} {N : ℕ → ℝ}
    (hu : Window U) (hv : Window V) (hd : Disjoint (closure U) (closure V))
    (hN : Tendsto N atTop atTop) :
    ∃ C, ∀ᶠ n in atTop, ∀ ω,
      (pair (magnify (N n) U) (magnify (N n) V) ω).cost ν ≤ C := by
  have hi : closure U ⊆ (closure V)ᶜ := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨δ,hδ,hg⟩ := hu.bounded.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hi
  obtain ⟨η,C,hη,_,h⟩ := exists_planeSeparatedBound ν (diam U) hδ
  refine ⟨Real.log C,?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.inv_tendsto_atTop.eventually_lt_const hη] with n hn ha
  intro ω
  let P := pair (magnify (N n) U) (magnify (N n) V) ω
  have hx (i) (h₁ : i ∈ P.first) : (N n)⁻¹ • position ω i ∈ U :=
    (mem_magnify_iff hn).mp ((mem_sites (hu.magnify hn).bounded).mp h₁)
  have hy (i) (h₂ : i ∈ P.second) : (N n)⁻¹ • position ω i ∈ V :=
    (mem_magnify_iff hn).mp ((mem_sites (hv.magnify hn).bounded).mp (Finset.mem_sdiff.mp h₂).1)
  have hs : PlaneSeparated (diam U) δ (N n)⁻¹ ω P.first P.second := by
    refine ⟨fun i h₁ j h₂ => dist_le_diam_of_mem hu.bounded (hx i h₁) (hx j h₂),?_⟩
    intro i h₁ j h₂
    exact le_of_not_gt fun hh => hg
      (mem_thickening_iff.mpr ⟨_,subset_closure (hx i h₁),hh⟩) (subset_closure (hy j h₂))
  exact Mutual.cmi_regionEntropy_le_log _ P.disjoint (h.joint (inv_pos.mpr hn) ha.le hs P.disjoint)

end UniqueCFT.ContactTransfer
end
