module

public import UniqueCFT.Conformal.Transfer.Bilateral.Mirror
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Projection of a unit bulk reading onto the physical plane has a
unit representative. The order comparison takes place in the ambient
field probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Coupling QFTModel.Ising3D
open UniqueCFT.Transfer (germSpace)

variable {μ : FieldLaw}

abbrev plane (μ : FieldLaw) := (germSpace μ Set.univ).orthogonalProjectionOnto

theorem plane_condExp (x : Lp ℝ 2 μ.toMeasure) :
    (plane μ x).val =ᵐ[μ.toMeasure] μ.toMeasure[x | globalGerm] := by
  have h := (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) (localGerm_le Set.univ)
  rw [Lp.toLp_coeFn] at h
  exact h

theorem plane_bound {x : Lp ℝ 2 μ.toMeasure} (hx : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) :
    ∀ᵐ ω ∂μ.toMeasure, |(plane μ x).val ω| ≤ 1 := by
  have hi := (Lp.memLp x).integrable (by norm_num)
  have hl := condExp_mono (m := globalGerm) (integrable_const (-1 : ℝ)) hi
    (hx.mono fun _ h => (abs_le.mp h).1)
  have hu := condExp_mono (m := globalGerm) hi (integrable_const (1 : ℝ))
    (hx.mono fun _ h => (abs_le.mp h).2)
  rw [condExp_const (localGerm_le Set.univ)] at hl hu
  filter_upwards [plane_condExp x,hl,hu] with ω h h₁ h₂
  rw [h]
  exact abs_le.mpr ⟨h₁,h₂⟩

end UniqueCFT.StripWindow.Interior.Bilateral
end
