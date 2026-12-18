module

public import StressTensor.Affine.Posterior.TiltBase
import Mathlib.Tactic.Ring

/-! Halving the dose preserves all conditional collision windows under
the same exterior tilt. Both exponential signs use the original bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory Filter UniqueCFT.Observation UniqueCFT.Observation.Mixture
open UniqueCFT.Observation.Collision

variable {Y : Type*} [MeasurableSpace Y] {μ ρ : Measure Y} {K : ℝ}

private theorem half_exp {u : Y → ℝ} (ht : Tilt μ ρ)
    (h : Integrable (fun y => Real.exp (u y)) ρ ∧ (∫ y, Real.exp (u y) ∂ρ) ≤ K) :
    Integrable (fun y => Real.exp (u y / 2)) μ ∧
      (∫ y, Real.exp (u y / 2) ∂μ) ≤ 2 * Real.sqrt K := by
  obtain ⟨g, hg, hg2, rfl⟩ := ht
  let f := fun y => Real.exp (u y / 2)
  have hf : AEStronglyMeasurable f ρ := by
    simp only [f, Real.exp_half]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h.1.aestronglyMeasurable
  have he (y : Y) : f y ^ 2 = Real.exp (u y) := by
    simp only [f, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  have hf2 : MemLp f 2 ρ := (memLp_two_iff_integrable_sq hf).mpr
    (by simpa only [he] using h.1)
  refine ⟨(hg.integrable_densityMeasure_iff _).mpr (hg2.memLp.integrable_mul hf2), ?_⟩
  rw [hg.integral_densityMeasure]
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr (by norm_num) : Real.HolderConjugate 2 2)
    (f := g) (g := f) (μ := ρ) (hg.positive.mono fun _ h => h.le)
    (.of_forall fun _ => (Real.exp_pos _).le) (by norm_num; exact hg2.memLp)
    (by norm_num; exact hf2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, he] at hc
  refine hc.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt h.2) (Real.sqrt_nonneg _) (by norm_num))
  simpa using Real.sqrt_le_sqrt hg2.integral_le

theorem Tilt.signed {u : Y → ℝ} (ht : Tilt μ ρ) (h : SignedMoment ρ u K) :
    SignedMoment μ (fun y => u y / 2) (2 * Real.sqrt K) := by
  exact ⟨half_exp ht h.pos, by simpa only [neg_div] using half_exp (u := fun y => -u y) ht h.neg⟩

theorem Tilt.window [IsProbabilityMeasure ρ]
    {Ω X : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace X] {p : Y → Ω → ℝ} {ξ : Ω → X → ℝ} {γ c a : ℝ} {κ : Measure X}
    (ht : Tilt μ ρ) (mp : ∀ i, Measurable (fun y => p y i)) (hp : ∀ y i, 0 ≤ p y i)
    (h1 : ∀ y, ∑ i, p y i = 1) (h : Window ρ p ξ γ c K κ a) :
    Window μ p ξ γ (c / 2) (2 * Real.sqrt K) κ a := by
  refine ⟨h.pos, h.integrable, ?_⟩
  have he (x : ℝ) : dose γ (c / 2) a * x = dose γ c a * x / 2 := by
    unfold dose
    ring
  simp only [he]
  exact (ht.replica mp hp h1).signed h.moment

end StressTensor.Affine.Posterior
end
