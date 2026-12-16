module

public import UniqueCFT.Lattice.GermJoin.Generated
public import UniqueCFT.Entropy.Transfer.GermClosure

/-! Extend generation to unbounded regions by bounded truncation.
Boundaries of the truncating disks can be included in the family of
ignored seams. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer.Realization

open MeasureTheory Filter Metric Set Bornology Entropy.Kosaki Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U Γ : Set ℂ}

/-- Readings of all sufficiently small neighborhoods off one seam
determine every event of the region modulo the original field law. -/
theorem germ_generated (r : Realization ν p a μ) (hj : SeparatedJoin μ)
    (m : FieldRecord) (hb : CurveCover (frontier U)) (hΓ : CurveCover Γ)
    (hloc : ∀ x ∈ interior U \ Γ, ∃ d : ℝ, 0 < d ∧ localGerm (ball x d) ≤ m.val) :
    germSpace μ U ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure := by
  let V (n : ℕ) := U ∩ closedBall (0 : ℂ) (n : ℝ)
  have hv n : IsBounded (V n) := isBounded_closedBall.subset inter_subset_right
  have hf n : CurveCover (frontier (V n)) := by
    apply CurveCover.mono (hb.union (CurveCover.sphere 0 (n : ℝ)))
    refine (frontier_inter_subset _ _).trans ?_
    exact union_subset_union inter_subset_left
      (inter_subset_right.trans frontier_closedBall_subset_sphere)
  rw [germSpace, lp_localGerm]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
    (isClosed_aestronglyMeasurable m.property)
  exact r.germ_bounded_le hj m (hv n) (hf n) hΓ fun x hx =>
    hloc x ⟨interior_mono inter_subset_left hx.1, hx.2⟩

end UniqueCFT.Transfer.Realization
end
