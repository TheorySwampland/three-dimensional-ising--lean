module

public import StressTensor.IsingIII.Score.Family.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing an integrable score with an observable having an exponential
moment. The same pointwise estimate proves integrability of the mixed
product and bounds its expectation. -/

@[expose] public section
namespace StressTensor.IsingIII.Score

open MeasureTheory

/-- A Young inequality for the specific entropy integrand in the score bound. -/
theorem entropy_young (z p t : ℝ) :
    t * |z * p| ≤ |z| * Real.log (1 + |z|) + Real.exp (t * |p|) := by
  let u := t * |p| - Real.log (1 + |z|)
  have h : |z| * u ≤ Real.exp (t * |p|) := by
    calc
      _ ≤ |z| * Real.exp u :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp u]) (abs_nonneg _)
      _ ≤ (1 + |z|) * Real.exp u :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
      _ = _ := by
        have hz : 0 < 1 + |z| := by positivity
        rw [show u = _ from rfl, Real.exp_sub, Real.exp_log hz, mul_div_cancel₀ _ hz.ne']
  rw [abs_mul]
  unfold u at h
  linarith only [h]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {Z P : Ω → ℝ} {t : ℝ}

/-- Finite entropy and one positive exponential moment imply integrability
of the product, even for unbounded observables. -/
theorem integrable_entropy_mul (hZ : Integrable Z ρ)
    (hE : Integrable (fun ω => |Z ω| * Real.log (1 + |Z ω|)) ρ)
    (hP : Measurable P) (ht : 0 < t)
    (hi : Integrable (fun ω => Real.exp (t * |P ω|)) ρ) :
    Integrable (fun ω => Z ω * P ω) ρ := by
  refine ((hE.add hi).div_const t).mono'
    (hZ.aestronglyMeasurable.mul hP.aestronglyMeasurable) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, le_div_iff₀ ht, mul_comm]
  exact entropy_young _ _ _

/-- An exponential moment of the test controls its pairing with the score. -/
theorem entropy_integral_bound (hE : Integrable (fun ω => |Z ω| * Real.log (1 + |Z ω|)) ρ)
    (hp : Integrable (fun ω => Z ω * P ω) ρ) (ht : 0 < t)
    (hi : Integrable (fun ω => Real.exp (t * |P ω|)) ρ) :
    t * |∫ ω, Z ω * P ω ∂ρ| ≤
      (∫ ω, |Z ω| * Real.log (1 + |Z ω|) ∂ρ) + ∫ ω, Real.exp (t * |P ω|) ∂ρ := by
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht.le).trans ?_
  rw [← integral_const_mul, ← integral_add hE hi]
  exact integral_mono (hp.abs.const_mul t) (hE.add hi) (fun _ => entropy_young _ _ _)

end StressTensor.IsingIII.Score
