module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Conditional second moments as domination of the observed marginal.
This formulation treats the receiving observation as an arbitrary
measurable map. No pointwise conditional density is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The squared slice observation F, after weighting the law and then
reading the receiving slice p, has density bounded by B². -/
def ConditionalSecond (μ : Measure Ω) (p : Ω → X) (F : Ω → ℝ) (B : ℝ) : Prop :=
  (μ.withDensity (fun ω => ENNReal.ofReal (F ω ^ 2))).map p ≤
    ENNReal.ofReal (B ^ 2) • μ.map p

variable {μ : Measure Ω} {p : Ω → X} {F : Ω → ℝ} {B : ℝ}

theorem conditionalSecond_of_sets (hp : Measurable p)
    (h : ∀ s : Set X, MeasurableSet s →
      (∫⁻ ω in p ⁻¹' s, ENNReal.ofReal (F ω ^ 2) ∂μ) ≤ ENNReal.ofReal (B^2) * μ (p ⁻¹' s)) :
    ConditionalSecond μ p F B := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hp hs, smul_apply, Measure.map_apply hp hs,
    withDensity_apply _ (hp hs), smul_eq_mul]
  exact h s hs

/-- The conditional estimate may be tested against an arbitrary square
integrable function of the receiving slice, without a boundedness cutoff. -/
theorem ConditionalSecond.weighted (h : ConditionalSecond μ p F B)
    (hp : Measurable p) (hF : Measurable F) {g : X → ℝ} (hg : Measurable g)
    (hn : ∀ v, 0 ≤ g v) (hi : Integrable (fun ω => g (p ω)) μ) :
    Integrable (fun ω => F ω ^ 2 * g (p ω)) μ ∧
      (∫ ω, F ω ^ 2 * g (p ω) ∂μ) ≤ B ^ 2 * ∫ ω, g (p ω) ∂μ := by
  have hpos : 0 ≤ᵐ[μ] (fun ω => F ω ^ 2 * g (p ω)) :=
    Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hn _)
  have hpos' : 0 ≤ᵐ[μ] (fun ω => g (p ω)) := Eventually.of_forall fun _ => hn _
  have h₀ := lintegral_mono' h (le_refl (fun z => ENNReal.ofReal (g z)))
  have hg' : Measurable (fun z => ENNReal.ofReal (g z)) := hg.ennreal_ofReal
  have hF' : Measurable (fun ω => ENNReal.ofReal (F ω ^ 2)) :=
    (hF.pow_const _).ennreal_ofReal
  rw [lintegral_map hg' hp, lintegral_smul_measure, lintegral_map hg' hp,
    lintegral_withDensity_eq_lintegral_mul μ hF' (g := fun ω => ENNReal.ofReal (g (p ω)))
      (hg'.comp hp), smul_eq_mul] at h₀
  have he : (∫⁻ ω, ENNReal.ofReal (F ω ^ 2 * g (p ω)) ∂μ) ≤
      ENNReal.ofReal (B^2 * ∫ ω, g (p ω) ∂μ) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_eq_lintegral_ofReal hi hpos']
    simpa only [Pi.mul_apply, ENNReal.ofReal_mul (sq_nonneg _)] using h₀
  have hi' : Integrable (fun ω => F ω ^ 2 * g (p ω)) μ :=
    ⟨((hF.pow_const 2).mul (hg.comp hp)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpos).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi', ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae hpos'))).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hi' hpos]

end UniqueCFT.Diamond.Domain
end
