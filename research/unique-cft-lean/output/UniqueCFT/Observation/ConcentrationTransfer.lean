module

public import UniqueCFT.Observation.ConcentrationSquare
public import UniqueCFT.Observation.Entropy.Moment
public import UniqueCFT.Observation.FiniteDifference.Covariance
import Mathlib.Tactic.Ring

/-!
Localizing a square exponential estimate. The local variable can have a
different observation space for every site. The density is needed only in
the second moment, and the approximation only after pulling the reference
statistic back to the actual coupling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.SquareExpBound

open MeasureTheory Real Filter

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {Γ : Measure X} {μ : Measure Ω} {u f : X → ℝ} {m g : Ω → ℝ}
  {Y : Ω → X} {a K D : ℝ}

/-- Change to a law with square-integrable density at the cost of doubling
the exponent on the reference side. -/
theorem reweight (h : SquareExpBound Γ f (2 * a) K)
    (hu : IsDensity Γ u) (h2 : RpowBound Γ u 2 K) :
    SquareExpBound (densityMeasure Γ u) f a K := by
  have hus : Integrable (fun x => u x ^ 2) Γ := by
    simpa only [Real.rpow_two] using h2.integrable
  have hule : (∫ x, u x ^ 2 ∂Γ) ≤ K := by
    simpa only [Real.rpow_two] using h2.integral_le
  let H (x : X) := exp (a * f x ^ 2)
  have he (x : X) : exp (2 * a * f x ^ 2) = H x ^ 2 := by
    rw [mul_assoc, two_mul, exp_add, sq (H x)]
  have hsm : AEStronglyMeasurable H Γ := by
    have hm : AEMeasurable (fun x => H x ^ 2) Γ := by
      simpa only [he] using h.integrable.aemeasurable
    have he' : H = (fun x => √(H x ^ 2)) :=
      funext fun x => (Real.sqrt_sq (exp_pos _).le).symm
    rw [he']
    exact hm.sqrt.aestronglyMeasurable
  have hI : Integrable (fun x => (u x ^ 2 + exp (2 * a * f x ^ 2)) / 2) Γ :=
    (hus.add h.integrable).div_const _
  have hle (x : X) : u x * H x ≤ (u x ^ 2 + exp (2 * a * f x ^ 2)) / 2 := by
    rw [he]
    nlinarith [sq_nonneg (u x - H x)]
  have hi : Integrable (fun x => u x * H x) Γ := hI.mono_nonneg
    (hu.integrable.aestronglyMeasurable.mul hsm)
    (hu.positive.mono fun _ hx => mul_nonneg hx.le (exp_pos _).le)
    (Eventually.of_forall hle)
  refine ⟨(hu.integrable_densityMeasure_iff _).mpr hi, ?_⟩
  rw [hu.integral_densityMeasure]
  refine (integral_mono hi hI hle).trans ?_
  rw [integral_div, integral_add hus h.integrable]
  linarith [h.integral_le]

/-- Pull back a reference estimate to any observation with that law. -/
theorem comp (h : SquareExpBound Γ f a K) (hY : MeasurePreserving Y μ Γ) :
    SquareExpBound μ (f ∘ Y) a K := by
  refine ⟨hY.integrable_comp_of_integrable h.integrable, ?_⟩
  have hm := h.integrable.aestronglyMeasurable
  rw [← hY.map_eq] at hm
  have he := integral_map hY.aemeasurable hm
  rw [hY.map_eq] at he
  exact he.symm.trans_le h.integral_le

/-- Transfer from a truncated statistic with a uniform squared error. -/
theorem approx (h : SquareExpBound μ g (2 * a) K) (ha : 0 ≤ a)
    (hm : AEMeasurable m μ) (hd : ∀ᵐ z ∂μ, (m z - g z) ^ 2 ≤ D) :
    SquareExpBound μ m a (exp (2 * a * D) * K) := by
  have hle : ∀ᵐ z ∂μ, exp (a * m z ^ 2) ≤ exp (2 * a * D) * exp (2 * a * g z ^ 2) := by
    filter_upwards [hd] with z hz
    rw [← exp_add, exp_le_exp]
    have hsq : m z ^ 2 ≤ 2 * D + 2 * g z ^ 2 := by nlinarith [sq_nonneg (m z - 2 * g z)]
    exact (mul_le_mul_of_nonneg_left hsq ha).trans_eq (by ring)
  have hI := h.integrable.const_mul (exp (2 * a * D))
  have hi := hI.mono_nonneg (aemeasurable_const.mul (hm.pow_const 2)).exp.aestronglyMeasurable
    (Eventually.of_forall fun _ => (exp_pos _).le) hle
  refine ⟨hi, (integral_mono_ae hi hI hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.integral_le (exp_pos _).le

/-- Cauchy transfer and deterministic truncation together cost a factor of
four in the square exponential parameter. -/
theorem localize (h : SquareExpBound Γ f (4 * a) K)
    (hu : IsDensity Γ u) (h2 : RpowBound Γ u 2 K)
    (hY : MeasurePreserving Y μ (densityMeasure Γ u))
    (ha : 0 ≤ a) (hm : AEMeasurable m μ) (hd : ∀ᵐ z ∂μ, (m z - f (Y z)) ^ 2 ≤ D) :
    SquareExpBound μ m a (exp (2 * a * D) * K) := by
  rw [show 4 * a = 2 * (2 * a) by ring] at h
  exact ((h.reweight hu h2).comp hY).approx ha hm hd

end UniqueCFT.Observation.SquareExpBound
end
