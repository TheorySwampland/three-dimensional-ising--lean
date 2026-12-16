module

public import UniqueCFT.Lattice.Strip.Window.Dual.Multiplier
public import UniqueCFT.Lattice.Strip.Window.Dual.Projection

/-! Updating only one side of the continuum sample is the tensor
product of the one-sided correction and the identity on the other side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open UniqueCFT.Transfer (germSpace)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

theorem update_left (u : Planar.Patch) :
    localUpdate r (some u) none = (tensor μ).act (Single.update r u) 1 := by
  change localMultiplier r (some u) none *
    ((exteriorSpace μ u.core ∅).starProjection * localMultiplier r (some u) none) = _
  rw [localMultiplier_eq, correction_eq, empty_correction, projection_act, projection_empty,
    TensorModel.act_mul, TensorModel.act_mul, mul_one, mul_one]
  rfl

theorem update_right (u : Planar.Patch) :
    localUpdate r none (some u) = (tensor μ).act 1 (Single.update r u) := by
  change localMultiplier r none (some u) *
    ((exteriorSpace μ ∅ u.core).starProjection * localMultiplier r none (some u)) = _
  rw [localMultiplier_eq, correction_eq, empty_correction, projection_act, projection_empty,
    TensorModel.act_mul, TensorModel.act_mul, mul_one, mul_one]
  rfl

private theorem multiplier_self {f : TemperedField → ℝ}
    (hf : Measurable[Coupling.globalGerm] f)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |f x| ≤ C) :
    IsSelfAdjoint (Single.multiply hf hb) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪(Single.multiply hf hb x).val,y.val⟫ = ⟪x.val,(Single.multiply hf hb y).val⟫
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Single.multiply_ae hf hb x, Single.multiply_ae hf hb y] with z hz hz'
  simp only [Real.inner_apply, hz, hz']
  ring

theorem generators_self (U : Set ℂ) :
    ∀ X ∈ Single.generators r U, IsSelfAdjoint X := by
  rintro X (⟨u,_,rfl⟩ | ⟨u,f,hf,hb,_,rfl⟩)
  · have ha : IsSelfAdjoint (Single.correction r u) := multiplier_self _ _
    have hs := isSelfAdjoint_starProjection (Single.region μ u.coreᶜ)
    exact hs.conjugate_self ha
  · exact multiplier_self _ _

end UniqueCFT.StripWindow.Germ
end

