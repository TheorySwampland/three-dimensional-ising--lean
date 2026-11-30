module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Mean bounds for a weighted sum of Schwartz coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped ENNReal

/-- The sum of the absolute coordinate evaluations divided by their radii. -/
def coordinateEnergy (e : ℕ → RealTest) (b : ℕ → ℝ) (u : TemperedField) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (‖u (e n)‖ / b n)

private theorem measurable_coordinateTerm (f : RealTest) (b : ℝ) :
    Measurable (fun u : TemperedField => ENNReal.ofReal (‖u f‖ / b)) :=
  (((continuous_eval_const f).norm.div_const b).measurable).ennreal_ofReal

theorem measurable_coordinateEnergy (e : ℕ → RealTest) (b : ℕ → ℝ) :
    Measurable (coordinateEnergy e b) :=
  Measurable.tsum fun n => measurable_coordinateTerm (e n) (b n)

theorem coordinateTerm_le_coordinateEnergy (e : ℕ → RealTest) (b : ℕ → ℝ)
    (u : TemperedField) (n : ℕ) :
    ENNReal.ofReal (‖u (e n)‖ / b n) ≤ coordinateEnergy e b u :=
  le_tsum (fun k => ENNReal.ofReal (‖u (e k)‖ / b k)) n

/-- Summable first-moment majorants give one bound for the mean energy of every law. -/
theorem lintegral_coordinateEnergy_le {laws : ℕ → FieldLaw} {e : ℕ → RealTest}
    {b m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hs : Summable m)
    (hbound : ∀ j n, (∫⁻ u : TemperedField, ENNReal.ofReal (‖u (e n)‖ / b n)
      ∂(laws j).toMeasure) ≤ ENNReal.ofReal (m n)) (j : ℕ) :
    (∫⁻ u, coordinateEnergy e b u ∂(laws j).toMeasure) ≤ ENNReal.ofReal (∑' n, m n) := by
  unfold coordinateEnergy
  rw [lintegral_tsum (fun n =>
    (measurable_coordinateTerm (e n) (b n)).aemeasurable), ENNReal.ofReal_tsum_of_nonneg hm hs]
  exact tsum_le_tsum (hbound j)

theorem ae_coordinateEnergy_lt_top {laws : ℕ → FieldLaw} {e : ℕ → RealTest}
    {b m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hs : Summable m)
    (hbound : ∀ j n, (∫⁻ u : TemperedField, ENNReal.ofReal (‖u (e n)‖ / b n)
      ∂(laws j).toMeasure) ≤ ENNReal.ofReal (m n)) (j : ℕ) :
    ∀ᵐ u ∂(laws j).toMeasure, coordinateEnergy e b u < ∞ :=
  ae_lt_top (measurable_coordinateEnergy e b)
    ((lintegral_coordinateEnergy_le hm hs hbound j).trans_lt ENNReal.ofReal_lt_top).ne

/-- The square root of a second-moment bound controls the absolute first moment. -/
theorem lintegral_coordinateTerm_le_of_secondMoment (law : FieldLaw) (f : RealTest)
    {b C : ℝ} (hb : 0 < b)
    (hint : Integrable (fun u : TemperedField => (u f) ^ 2) law.toMeasure)
    (hbound : (∫ u : TemperedField, (u f) ^ 2 ∂law.toMeasure) ≤ C) :
    (∫⁻ u : TemperedField, ENNReal.ofReal (‖u f‖ / b) ∂law.toMeasure) ≤
      ENNReal.ofReal (Real.sqrt C / b) := by
  have hf : Continuous (fun u : TemperedField => u f) := continuous_eval_const f
  have hL2 := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).2 hint
  have hLp : MemLp (fun u : TemperedField => u f) (ENNReal.ofReal 2) law.toMeasure := by
    simpa using hL2
  have hnorm : (∫ u : TemperedField, ‖u f‖ ∂law.toMeasure) ≤
      Real.sqrt (∫ u : TemperedField, (u f) ^ 2 ∂law.toMeasure) := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.norm_eq_abs, Real.rpow_two] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hLp (memLp_const (1 : ℝ))
  have hL1 := hL2.integrable (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal (hL1.norm.div_const b)
    (ae_of_all _ fun u : TemperedField => div_nonneg (norm_nonneg (u f)) hb.le), integral_div]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hnorm.trans (Real.sqrt_le_sqrt hbound)) hb.le)

/-- Summable weighted square roots of second-moment bounds control the mean energy. -/
theorem lintegral_coordinateEnergy_le_of_secondMoments {laws : ℕ → FieldLaw}
    {e : ℕ → RealTest} {b C : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hs : Summable (fun n => Real.sqrt (C n) / b n))
    (hint : ∀ j n, Integrable (fun u : TemperedField => (u (e n)) ^ 2) (laws j).toMeasure)
    (hbound : ∀ j n, (∫ u : TemperedField, (u (e n)) ^ 2 ∂(laws j).toMeasure) ≤ C n)
    (j : ℕ) :
    (∫⁻ u, coordinateEnergy e b u ∂(laws j).toMeasure) ≤
      ENNReal.ofReal (∑' n, Real.sqrt (C n) / b n) :=
  lintegral_coordinateEnergy_le (fun n => div_nonneg (Real.sqrt_nonneg _) (hb n).le) hs
    (fun j n => lintegral_coordinateTerm_le_of_secondMoment (laws j) (e n) (hb n)
      (hint j n) (hbound j n)) j

/-- Two extra powers in the coordinate radii suffice for polynomial second-moment bounds. -/
theorem summable_sqrt_poly_div (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    Summable (fun n : ℕ => Real.sqrt (C * (1 + (n : ℝ)) ^ d) / (1 + (n : ℝ)) ^ (d + 2)) := by
  have hseries : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  refine (hseries.mul_left (1 + C)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  let x : ℝ := 1 + (n : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hxpow : 1 ≤ x ^ d := one_le_pow₀ hx
  have hCpow : 0 ≤ C * x ^ d := mul_nonneg hC (zero_le_one.trans hxpow)
  have hsqrt : Real.sqrt (C * x ^ d) ≤ (1 + C) * x ^ d := calc
    Real.sqrt (C * x ^ d) ≤ Real.sqrt (1 + C * x ^ d) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    _ ≤ 1 + C * x ^ d := Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_right hCpow))
    _ ≤ (1 + C) * x ^ d := by simpa only [add_mul, one_mul] using add_le_add_left hxpow (C * x ^ d)
  change Real.sqrt (C * x ^ d) / x ^ (d + 2) ≤ (1 + C) * (1 / x ^ 2)
  calc
    _ ≤ (1 + C) * x ^ d / x ^ (d + 2) :=
      div_le_div_of_nonneg_right hsqrt (pow_nonneg (zero_le_one.trans hx) _)
    _ = (1 + C) * (1 / x ^ 2) := by
      rw [pow_add, mul_comm (x ^ d) (x ^ 2), mul_div_mul_right _ _ (zero_lt_one.trans_le hxpow).ne',
        mul_one_div]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
