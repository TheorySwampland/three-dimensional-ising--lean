module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import PositiveFourth.UnitMoment

/-!
# Non-Gaussian observables under a change of field units

The inverse change of test function preserves a marginal law exactly.
Fourth cumulants and truncated four-point functions acquire a common
fourth power, preserving strict negativity and nonvanishing.
-/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory

/-- A marginal of the original field is a marginal of the scaled field
after applying the inverse multiplier to the test function. -/
theorem marginal_scale {μ : FieldLaw} (h : HasNonGaussianMarginal μ) {c : ℝ}
    (hc : 0 < c) : HasNonGaussianMarginal (μ.map (fun ω => c • ω)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨c⁻¹ • f, ?_⟩
  intro m v
  have he : ((fun ω : TemperedField => ω (c⁻¹ • f)) ∘ (fun ω => c • ω)) =
      (fun ω : TemperedField => ω f) := by
    funext ω
    simp only [Function.comp_apply, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map
    (continuous_eval_const (c⁻¹ • f)).measurable (continuous_const_smul c).measurable, he]
  exact hf m v

private theorem wickSum_mul_sq {K : Type*} [CommSemiring K] (c : K)
    (C : Fin 4 → Fin 4 → K) :
    wickSum (fun i j => c ^ 2 * C i j) = c ^ 4 * wickSum C := by
  unfold wickSum
  ring

/-- Both the fourth moment and each product of second moments are
homogeneous of degree four in the field. -/
theorem cumulant_scale (μ : FieldLaw) (c : ℝ) (f : Fin 4 → RealTest) :
    centeredFourthCumulant (μ.map (fun ω => c • ω)).toMeasure (fun i ω => ω (f i)) =
      c ^ 4 * centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i)) := by
  have hm {n : ℕ} (g : Fin n → RealTest) :
      mixedMoment (μ.map (fun ω => c • ω)) g = c ^ n * mixedMoment μ g :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.mixedMoment_fieldLaw_smul μ c g
  have h₄ := hm f
  unfold mixedMoment at h₄
  have h₂ (i j : Fin 4) :
      (∫ ω : TemperedField, ω (f i) * ω (f j) ∂(μ.map (fun ω => c • ω)).toMeasure) =
        c ^ 2 * ∫ ω : TemperedField, ω (f i) * ω (f j) ∂μ.toMeasure := by
    simpa [mixedMoment, Fin.prod_univ_two] using hm ![f i, f j]
  unfold centeredFourthCumulant
  simp_rw [h₄, h₂, wickSum_mul_sq, mul_sub]

/-- Strict negativity is unchanged for every admissible quartet of tests. -/
theorem negative_scale {μ : FieldLaw} (h : HasNegativeFourthCumulants μ) {c : ℝ}
    (hc : 0 < c) : HasNegativeFourthCumulants (μ.map (fun ω => c • ω)) := by
  intro f hf
  rw [cumulant_scale]
  exact mul_neg_of_pos_of_neg (pow_pos hc _) (h f hf)

/-- A product test detecting failure of Wick factorization still detects
it after rescaling, since both sides are multiplied by a nonzero c⁴. -/
theorem truncated_scale {W V : NPointFamily 2} {c : ℝ}
    (h : HasNonzeroTruncatedFourPoint W) (hc : 0 < c)
    (hV : ∀ n f, V n f = (c : ℂ) ^ n * W n f) : HasNonzeroTruncatedFourPoint V := by
  obtain ⟨f, F, P, hF, hP, hne⟩ := h
  refine ⟨f, F, P, hF, hP, ?_⟩
  simp_rw [hV, wickSum_mul_sq]
  exact fun he => hne (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne')) he)

end IsingI
end
