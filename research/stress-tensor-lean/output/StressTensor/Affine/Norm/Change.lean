module

public import StressTensor.Affine.Norm.Conditional
public import UniqueCFT.Observation.MixtureConditionalInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Change the reference measure for a conditional score. A physical
mask may act both inside and outside the patch. The only unconditional
Gaussian measure retained in the estimates is fresh noise on the patch. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open MeasureTheory UniqueCFT.Observation
open ProbabilityTheory (stdGaussian)
open UniqueCFT.Observation.Mixture
open Translation (IntegralBound)

private theorem weighted_square {d : ℝ} (hd : 0 < d) (q s : ℝ) :
    q * s ^ 2 ≤ q ^ 4 + d⁻¹ ^ 8 + 2 * (d * s) ^ 4 := by
  have hid : q * s ^ 2 = (q * d⁻¹ ^ 2) * (d * s) ^ 2 := by
    rw [mul_pow, ← mul_assoc, mul_assoc q, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, mul_one]
  rw [hid]
  nlinarith only [sq_nonneg (q * d⁻¹ ^ 2 - (d * s) ^ 2),
    sq_nonneg (q ^ 2 - d⁻¹ ^ 4), sq_nonneg (q ^ 2), sq_nonneg (d⁻¹ ^ 4),
    sq_nonneg ((d * s) ^ 2)]

variable {X : Type*} [MeasurableSpace X]

theorem reciprocal_eighth {ρ : Measure X} {d : X → ℝ} {A : ℝ}
    (h : RpowBound ρ d (-8) A) (hd : ∀ x, 0 < d x) :
    IntegralBound ρ (fun x => (d x)⁻¹ ^ 8) A := by
  have he (x : X) : d x ^ (-(8 : ℝ)) = (d x)⁻¹ ^ (8 : ℕ) := by
    rw [Real.rpow_neg (hd x).le, inv_pow]
    exact congrArg Inv.inv (by exact_mod_cast Real.rpow_natCast (d x) 8)
  exact ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.integral_le⟩

theorem score_change {ρ : Measure X} {q d s : X → ℝ} {A B C : ℝ}
    (hq : IsDensity ρ q) (mq : Measurable q) (hq' : ∀ x, 0 < q x) (hd : ∀ x, 0 < d x) (ms : Measurable s)
    (hQ : RpowBound ρ q 4 A) (hD : RpowBound ρ d (-8) B)
    (hT : IntegralBound ρ (fun x => (d x * s x) ^ 4) C) :
    L2Bound (densityMeasure ρ q) s (Real.sqrt (A + B + 2*C)) := by
  have h := ((IntegralBound.fourth hQ).add (reciprocal_eighth hD hd)).add
    (hT.scale (show (0 : ℝ) ≤ 2 by norm_num))
  have hi : IntegralBound (densityMeasure ρ q) (fun x => s x ^ 2) (A + B + 2*C) :=
    IntegralBound.under_density hq (h.mono (mq.mul (ms.pow_const _))
      (fun x => mul_nonneg (hq' x).le (sq_nonneg _)) (fun x => weighted_square (hd x) _ _))
  exact L2Bound.of_integral_le ((memLp_two_iff_integrable_sq ms.aestronglyMeasurable).mpr
    hi.integrable) (Real.sqrt_nonneg _) (hi.le.trans_eq (Real.sq_sqrt ((integral_nonneg fun _ => sq_nonneg _).trans hi.le)).symm)

variable {Ω E F Y : Type*} [Fintype Ω] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [BorelSpace Y] [FiniteDimensional ℝ Y]

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (Y × F)) (p : Ω → ℝ) (S U V : Ω → E)
  (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

/-- Fresh noise paired with the physical exterior report. -/
def reference : Measure (Y × F) :=
  (Local.reportLaw p (exterior L U)).prod (stdGaussian F)

include hp h1

theorem split_score_l2 {A B C : ℝ} (hV : ∀ i, exterior L V i = 0)
    (hQ : RpowBound (reference L p U) (interiorDensity L p U) 4 A)
    (hD : RpowBound (reference L p U) (interiorDensity L p S) (-8) B)
    (hT : IntegralBound (reference L p U) (fun z =>
      conditionalTangent (posterior p (exterior L S)) (interiorSignal L S)
        (interiorSignal L V) z ^ 4) C) :
    L2Bound (Local.reportLaw p U) (Local.score p S V) (Real.sqrt (A + B + 2*C)) := by
  let ρ := Local.reportLaw p (exterior L U)
  let : IsProbabilityMeasure ρ := Local.probability_report p _ hp h1
  have hpos (W : Ω → E) (z : Y × F) : 0 < interiorDensity L p W z :=
    density_pos _ _ (posterior_nonneg p (exterior L W) hp h1 z.1)
      (sum_posterior p (exterior L W) hp h1 z.1) z.2
  have h := score_change (isDensity_interiorDensity L p U hp h1 ρ)
    (measurable_interiorDensity L p U) (hpos U) (hpos S)
    (measurable_conditionalScore _ (interiorSignal L S) (interiorSignal L V)
      (measurable_posterior p (exterior L S))) hQ hD (C := C)
  have hi := h (by
    unfold interiorDensity
    simp_rw [conditional_weight _ _ _ (posterior_nonneg p (exterior L S) hp h1)
      (sum_posterior p (exterior L S) hp h1)]
    exact hT)
  exact (hi.comp (Mixture.measurePreserving_split L p U hp h1)).congr
    (Filter.Eventually.of_forall fun y => (score_split L p S V hp h1 hV y).symm)

end StressTensor.Affine.Norm
end
