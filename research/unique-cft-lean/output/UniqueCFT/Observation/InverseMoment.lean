module

public import UniqueCFT.Observation.Concentration
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-!
Two-sided moments of a normalized density. Normalization is used through the
tangent inequality for the opposite power at one. The independent-copy
comparison therefore controls both signs with the same constant, even when
the energy is bounded only on average over an external observation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter

private theorem tangent_pow {x q : ℝ} (hx : 0 < x) (hq : q ≤ 0 ∨ 1 ≤ q) :
    1 + q * (x - 1) ≤ x ^ q := by
  rcases hq with hq | hq
  · rw [rpow_def_of_pos hx, mul_comm (log x), add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos hx) hq)
      _).trans (add_one_le_exp _)
  · simpa only [add_sub_cancel] using
      one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith) hq

private theorem tangent_ratio {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 ≤ p ∨ p ≤ -1) :
    x ^ p * (1 + (-p) * (y - 1)) ≤ exp (p * (log x - log y)) := by
  have hq : -p ≤ 0 ∨ 1 ≤ -p := by rcases hp with h | h <;> [left; right] <;> linarith
  calc
    _ ≤ x ^ p * y ^ (-p) := mul_le_mul_of_nonneg_left (tangent_pow hy hq)
      (rpow_nonneg hx.le p)
    _ = _ := by
      rw [rpow_def_of_pos hx, rpow_def_of_pos hy, ← exp_add]
      congr 1
      ring

private theorem density_power_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} {x p : ℝ}
    (hu : IsDensity μ u) (hx : 0 < x) (hp : 0 ≤ p ∨ p ≤ -1)
    (hi : Integrable (fun y => exp (p * (log x - log (u y)))) μ) :
    x ^ p ≤ ∫ y, exp (p * (log x - log (u y))) ∂μ := by
  have hI : Integrable (fun y => -p * (u y - 1)) μ := (hu.integrable.sub (integrable_const 1)).const_mul (-p)
  have h := ((integrable_const 1).add hI).const_mul (x ^ p)
  have he : (∫ y, x ^ p * (1 + (-p) * (u y - 1)) ∂μ) = x ^ p := by
    rw [integral_const_mul, integral_add (integrable_const _) hI, integral_const_mul,
      integral_sub hu.integrable (integrable_const _), hu.integral_eq_one]
    simp
  rw [← he]
  refine integral_mono_ae h hi ?_
  filter_upwards [hu.positive] with y hy using tangent_ratio hx hy hp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {u : E → ℝ} {p : ℝ}

/-- Every nonnegative power, and every power at most `-1`, is bounded by
the corresponding exponential derivative energy. -/
theorem rpowBound_energy (hu : IsDensity (stdGaussian E) u)
    (hf : ContDiff ℝ 1 (log ∘ u)) (hp : 0 ≤ p ∨ p ≤ -1)
    (hi : Integrable (energy p (log ∘ u)) (stdGaussian E)) :
    RpowBound (stdGaussian E) u p (∫ x, energy p (log ∘ u) x ∂stdGaussian E) := by
  obtain ⟨hI, he⟩ := exp_difference_le hf hi
  have hle : ∀ᵐ x ∂stdGaussian E, u x ^ p ≤
      ∫ y, exp (p * (log (u x) - log (u y))) ∂stdGaussian E := by
    filter_upwards [hu.positive, hI.prod_right_ae] with x hx hxy
    exact density_power_le hu hx hp hxy
  have hpi := hI.integral_prod_left.mono_nonneg
    (hu.integrable.aemeasurable.pow_const p).aestronglyMeasurable
    (hu.positive.mono fun _ h => rpow_nonneg h.le p) hle
  rw [integral_prod _ hI] at he
  exact ⟨hpi, (integral_mono_ae hpi hI.integral_prod_left hle).trans he⟩

/-- Positive and inverse moments with a common energy bound. -/
theorem moments_energy (hu : IsDensity (stdGaussian E) u)
    (hf : ContDiff ℝ 1 (log ∘ u)) (hp : 1 ≤ p)
    (hi : Integrable (energy p (log ∘ u)) (stdGaussian E)) :
    let K := ∫ x, energy p (log ∘ u) x ∂stdGaussian E
    RpowBound (stdGaussian E) u p K ∧ RpowBound (stdGaussian E) u (-p) K := by
  refine ⟨rpowBound_energy hu hf (Or.inl (zero_le_one.trans hp)) hi, ?_⟩
  simpa only [energy_neg] using rpowBound_energy hu hf (Or.inr (neg_le_neg hp))
    (by rw [energy_neg]; exact hi)

section External

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [SFinite ν] {U : B → E → ℝ}

/-- The gradient differentiates only the local variable. The external law is arbitrary. -/
def localEnergy (p : ℝ) (U : B → E → ℝ) (z : B × E) : ℝ :=
  energy p (log ∘ U z.1) z.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] in
theorem localEnergy_neg (p : ℝ) (U : B → E → ℝ) :
    localEnergy (-p) U = localEnergy p U := by
  ext
  simp [localEnergy, energy_neg]

/-- External observations are averaged after applying the comparison conditionally.
No uniform moment or gradient estimate in the external variable is required. -/
theorem rpowBound_localEnergy
    (hm : AEMeasurable (Function.uncurry U) (ν.prod (stdGaussian E)))
    (hu : ∀ᵐ b ∂ν, IsDensity (stdGaussian E) (U b))
    (hf : ∀ᵐ b ∂ν, ContDiff ℝ 1 (log ∘ U b)) (hp : 0 ≤ p ∨ p ≤ -1)
    (hi : Integrable (localEnergy p U) (ν.prod (stdGaussian E))) :
    RpowBound (ν.prod (stdGaussian E)) (Function.uncurry U) p
      (∫ z, localEnergy p U z ∂ν.prod (stdGaussian E)) := by
  have hb : ∀ᵐ b ∂ν, RpowBound (stdGaussian E) (U b) p
      (∫ x, localEnergy p U (b, x) ∂stdGaussian E) := by
    filter_upwards [hu, hf, hi.prod_right_ae] with b h1 h2 h3
    exact rpowBound_energy h1 h2 hp h3
  have hl : ∀ᵐ b ∂ν, (∫ x, U b x ^ p ∂stdGaussian E) ≤
      ∫ x, localEnergy p U (b, x) ∂stdGaussian E :=
    hb.mono (fun _ h => h.integral_le)
  have hI : Integrable (fun z => Function.uncurry U z ^ p) (ν.prod (stdGaussian E)) := by
    refine (integrable_prod_iff (hm.pow_const p).aestronglyMeasurable).mpr
      ⟨hb.mono (fun _ h => h.integrable), ?_⟩
    refine hi.integral_prod_left.mono_nonneg ?_ ?_ ?_
    · exact (hm.pow_const p).aestronglyMeasurable.norm.integral_prod_right'
    · exact Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)
    · filter_upwards [hu, hl] with b h hle
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hle
      filter_upwards [h.positive] with x hx using Real.norm_of_nonneg (rpow_nonneg hx.le p)
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI, integral_prod _ hi]
  exact integral_mono_ae hI.integral_prod_left hi.integral_prod_left hl

/-- The common averaged gradient bound for both signs of the moment. -/
theorem moments_localEnergy
    (hm : AEMeasurable (Function.uncurry U) (ν.prod (stdGaussian E)))
    (hu : ∀ᵐ b ∂ν, IsDensity (stdGaussian E) (U b))
    (hf : ∀ᵐ b ∂ν, ContDiff ℝ 1 (log ∘ U b)) (hp : 1 ≤ p)
    (hi : Integrable (localEnergy p U) (ν.prod (stdGaussian E))) :
    let μ := ν.prod (stdGaussian E)
    let K := ∫ z, localEnergy p U z ∂μ
    RpowBound μ (Function.uncurry U) p K ∧ RpowBound μ (Function.uncurry U) (-p) K := by
  refine ⟨rpowBound_localEnergy hm hu hf (Or.inl (zero_le_one.trans hp)) hi, ?_⟩
  simpa only [localEnergy_neg] using rpowBound_localEnergy hm hu hf (Or.inr (neg_le_neg hp))
    (by rw [localEnergy_neg]; exact hi)

end External

end UniqueCFT.Observation.Gaussian
end
