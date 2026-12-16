module

public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
public import UniqueCFT.Lattice.Transfer.SingleProxy

/-! Each real coordinate of a complex local operator has a Euclidean
representative in a fixed dilation of its localization ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Entropy Planar QFTModel.Ising3D
open Coupling (globalGerm localField)
open UniqueCFT.Transfer (proxyBall farAbove)
open scoped RealInnerProductSpace

namespace RealForm

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : RealForm E H) (T : H →L[ℂ] H)

theorem re_norm : ‖F.re T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (F.norm_proj _).trans ((T.le_opNorm (F.lift v)).trans_eq (by rw [F.norm_lift]))

theorem coord_norm (i : Bool) : ‖F.coord T i‖ ≤ ‖T‖ := by
  cases i
  · apply (F.re_norm (-Complex.I • T)).trans_eq
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  · exact F.re_norm T

end RealForm

theorem nearby_coord {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (D : Records μ) {U : Set ℂ}
    {T : Space globalGerm μ.toMeasure →L[ℂ] Space globalGerm μ.toMeasure}
    (hT : T ∈ D.net U) (i : Bool) :
    Single.FiniteClosure r U ((magnetic μ).coord T i) := by
  rw [D.unique_of_limit (ν := ν) r.limit (Records.ofRealization r)] at hT
  exact (magnetic μ).nearby (net_le r U hT) i

theorem exists_coordinate_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (_r : UniqueCFT.Transfer.Realization ν p a μ) (D : Records μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ T ∈ D.net (ball z h), ∀ i : Bool,
      ∃ w ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖T‖ + 1) ∧
        ∀ b ∈ lpMeas ℝ ℝ (localField (farAbove z h)) 2 μ.toMeasure,
          ⟪w,b⟫ = ⟪((magnetic μ).coord T i (Single.one μ)).val,b⟫ := by
  obtain ⟨C,hC,h⟩ := UniqueCFT.Transfer.exists_single_proxy ν
  refine ⟨C,hC,?_⟩
  intro p a μ r D z t ht T hT i
  obtain ⟨w,hw,hb,he⟩ := h r z ht _ (nearby_coord r D hT i)
  exact ⟨w,hw,hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((magnetic μ).coord_norm T i) le_rfl) (zero_le_one.trans hC)),he⟩

end UniqueCFT.StripWindow.Interior
end
