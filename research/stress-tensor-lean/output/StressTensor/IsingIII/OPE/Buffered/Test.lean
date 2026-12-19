module

public import StressTensor.Joint.Fusion.Bound
import StressTensor.KernelScale.Rectangles
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional projection against an integrable exterior reading.
Only the inserted real vector needs a uniform cap. The exterior
reading can be complex and need not have a second moment. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (Ambient)

variable {μ : FieldLaw} {U : Set (Point 2)} {F : Ambient μ} {ε : ℝ}

/-- Move the projection to the inserted factor, leaving the exterior
function intact. This works with any real Banach space of values. -/
theorem test_exchange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hf : Joint.Capped (μ := μ) F) (G : TemperedField → E)
    (hG : AEStronglyMeasurable[localField U] G μ.toMeasure) (hi : Integrable G μ.toMeasure) :
    Integrable (fun ω => F ω • G ω) μ.toMeasure ∧
      (∫ ω, F ω • G ω ∂μ.toMeasure) =
        ∫ ω, (KernelScale.space μ U).starProjection F ω • G ω ∂μ.toMeasure := by
  obtain ⟨C,hC⟩ := hf
  have hfg := hi.bdd_smul C (Lp.aestronglyMeasurable F)
    (by simpa only [Real.norm_eq_abs] using hC)
  have hp := condExp_smul_of_aestronglyMeasurable_right
    ((Lp.memLp F).integrable (by norm_num)) hfg hG
  refine ⟨hfg, ?_⟩
  change (∫ ω, (⇑F • G) ω ∂μ.toMeasure) = _
  rw [← integral_condExp (localField_le U)]
  apply integral_congr_ae
  filter_upwards [hp,KernelScale.projection_condExp (U := U) F] with ω he hω
  exact he.trans (congrArg (fun a : ℝ => a • G ω) hω.symm)

/-- A cap on the exterior prediction controls a complex test with
constant one times its L¹ norm. -/
theorem test_bound (hf : Joint.Capped (μ := μ) F) (hε : 0 ≤ ε)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |((KernelScale.space μ U).starProjection F) ω| ≤ ε)
    (G : TemperedField → ℂ) (hG : AEStronglyMeasurable[localField U] G μ.toMeasure)
    (hi : Integrable G μ.toMeasure) :
    Integrable (fun ω => (F ω : ℂ) * G ω) μ.toMeasure ∧
      ‖∫ ω, (F ω : ℂ) * G ω ∂μ.toMeasure‖ ≤ ε * ∫ ω, ‖G ω‖ ∂μ.toMeasure := by
  obtain ⟨hfg,he⟩ := test_exchange hf G hG hi
  simp only [← Complex.real_smul]
  refine ⟨hfg, ?_⟩
  rw [he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul ε) ?_
  filter_upwards [hb] with ω hω
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hω le_rfl (norm_nonneg _) hε

end StressTensor.IsingIII.OPE.Buffered
