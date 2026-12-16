module

public import UniqueCFT.Observation.Overlap.Product
import Mathlib.Tactic.Linarith

/-! The squared two-point moment under an exterior observation can be
bounded by a deterministic conditional covariance estimate and fourth
moments of the conditional means. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory

variable {B Ω X : Type*} [Fintype Ω]

/-- Mean of the signal at one location. -/
def signalMean (p : Ω → ℝ) (ξ : Ω → X → ℝ) (x : X) : ℝ :=
  ∑ s, p s * ξ s x

/-- Conditional signal covariance in the finite model. -/
def signalCovariance (p : Ω → ℝ) (ξ : Ω → X → ℝ) (x : Fin 2 → X) : ℝ :=
  weightedMoment p (fun _ => 1) ξ x - signalMean p ξ (x 0) * signalMean p ξ (x 1)

theorem signalCovariance_eq (p : Ω → ℝ) (ξ : Ω → X → ℝ) (x : Fin 2 → X) :
    signalCovariance p ξ x = (∑ s, p s * (ξ s (x 0) * ξ s (x 1))) -
      signalMean p ξ (x 0) * signalMean p ξ (x 1) := by
  simp only [signalCovariance, weightedMoment, mul_one, Fin.prod_univ_two]

/-- A conditional covariance estimate with profile t costs its square.
The two residual terms depend on only one label each. -/
theorem square_le_fourth {v x y D t : ℝ} (h : |v - x * y| ≤ D * (1 + t)) :
    v ^ 2 ≤ 4 * D ^ 2 * (1 + t ^ 2) + x ^ 4 + y ^ 4 := by
  have h₁ : (v - x * y) ^ 2 ≤ (D * (1 + t)) ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  have h₂ : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by linarith only [sq_nonneg (1 - t)]
  rw [mul_pow] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg D),
    sq_nonneg (v - 2 * x * y), sq_nonneg (x ^ 2 - y ^ 2)]

variable [MeasurableSpace B] [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
    {D C : ℝ} {t : (Fin 2 → X) → ℝ}

/-- A uniform averaged bound with no pointwise hypothesis on the exterior
means. Each fourth moment is taken in the actual exterior law. -/
theorem pair_majorant_of_fourth
    (hmean : ∀ᵐ y ∂ν, Integrable (fun b => signalMean (p b) ξ y ^ 4) ρ ∧
      (∫ b, signalMean (p b) ξ y ^ 4 ∂ρ) ≤ C)
    (hcov : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => ν),
      ∀ᵐ b ∂ρ, |signalCovariance (p b) ξ x| ≤ D * (1 + t x)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => ν),
      (∫ b, weightedMoment (p b) (fun _ => 1) ξ x ^ 2 ∂ρ) ≤
        4 * D ^ 2 * (1 + t x ^ 2) + 2 * C := by
  filter_upwards [hcov,
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => ν) 0).ae hmean,
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => ν) 1).ae hmean] with x hv h₀ h₁
  let T := 4 * D ^ 2 * (1 + t x ^ 2)
  have ht := integrable_const (μ := ρ) T
  have hi := (ht.add h₀.1).add h₁.1
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    (hv.mono fun _ h => square_le_fourth h)).trans
  rw [integral_add' (ht.add h₀.1) h₁.1, integral_add' ht h₀.1,
    integral_const, probReal_univ, one_smul]
  exact (add_le_add (add_le_add le_rfl h₀.2) h₁.2).trans_eq (by unfold T; ring)

end UniqueCFT.Overlap
end
