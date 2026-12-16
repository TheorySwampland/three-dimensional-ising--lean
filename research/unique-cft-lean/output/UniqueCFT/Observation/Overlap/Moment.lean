module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Mixed absolute moments of signed overlaps. Only the individual
two-sided exponential moments enter. No independence across the
observation windows is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory

variable {m : ℕ} {c : Fin m → ℝ}

/-- A single factorial term is dominated by the two-sided exponential. -/
theorem abs_pow_le_exp (x : ℝ) (m : ℕ) :
    |x| ^ m ≤ m.factorial * (Real.exp x + Real.exp (-x)) := by
  have h := (div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp |x| (abs_nonneg _) m)
  rw [mul_comm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- AM–GM charges each factor to the exponential moment of its own window. -/
theorem abs_product_bound (hm : m ≠ 0) (hc : ∀ i, 0 < c i) (o : Fin m → ℝ) :
    (∏ i, |o i|) ≤ (∏ i, (c i)⁻¹) * ((m : ℝ)⁻¹ * (m.factorial : ℝ)) *
      ∑ i, (Real.exp (c i * o i) + Real.exp (-(c i * o i))) := by
  have hw : (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hm)
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (m : ℝ)⁻¹) (fun i => |c i * o i| ^ m)
    (fun _ _ => by positivity) hw (fun _ _ => by positivity)
  simp only [Real.pow_rpow_inv_natCast (abs_nonneg _) hm] at hg
  rw [mul_assoc]
  have hprod : (∏ i, |o i|) = (∏ i, (c i)⁻¹) * ∏ i, |c i * o i| := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [abs_mul, abs_of_pos (hc i), inv_mul_cancel_left₀ (hc i).ne']
  rw [hprod]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hc i)).le)
  apply hg.trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_pow_le_exp _ m) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {o : Fin m → Ω → ℝ} {K : ℝ}

/-- Signed exponential moments imply a joint absolute-product bound,
including order zero. The factorial is paid only once. -/
theorem abs_product_expectation (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (ho : ∀ i, Measurable (o i))
    (hpos : ∀ i, Integrable (fun ω => Real.exp (c i * o i ω)) μ ∧
      (∫ ω, Real.exp (c i * o i ω) ∂μ) ≤ K)
    (hneg : ∀ i, Integrable (fun ω => Real.exp (-(c i * o i ω))) μ ∧
      (∫ ω, Real.exp (-(c i * o i ω)) ∂μ) ≤ K) :
    Integrable (fun ω => ∏ i, |o i ω|) μ ∧
      (∫ ω, ∏ i, |o i ω| ∂μ) ≤ 2 * K * (m.factorial : ℝ) * ∏ i, (c i)⁻¹ := by
  by_cases hm : m = 0
  · subst m
    simpa using (show (1 : ℝ) ≤ 2 * K from by linarith)
  let f (i : Fin m) (ω : Ω) := Real.exp (c i * o i ω) + Real.exp (-(c i * o i ω))
  let B := (∏ i, (c i)⁻¹) * ((m : ℝ)⁻¹ * (m.factorial : ℝ))
  have hB : 0 ≤ B :=
    mul_nonneg (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hc i)).le) (by positivity)
  have hf (i : Fin m) : Integrable (f i) μ := (hpos i).1.add (hneg i).1
  have hi : Integrable (fun ω => B * ∑ i, f i ω) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hf i)).const_mul _
  have hbound (ω : Ω) : (∏ i, |o i ω|) ≤ B * ∑ i, f i ω :=
    abs_product_bound hm hc (fun i => o i ω)
  have hprod : Integrable (fun ω => ∏ i, |o i ω|) μ := by
    apply hi.mono_nonneg (Measurable.aestronglyMeasurable (by fun_prop))
    · exact Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
    · exact Filter.Eventually.of_forall hbound
  refine ⟨hprod, (integral_mono hprod hi hbound).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hf i]
  have hsum : (∑ i, ∫ ω, f i ω ∂μ) ≤ (m : ℝ) * (K + K) := by
    have he (i : Fin m) : (∫ ω, f i ω ∂μ) ≤ K + K := by
      unfold f
      rw [integral_add (hpos i).1 (hneg i).1]
      exact add_le_add (hpos i).2 (hneg i).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  apply (mul_le_mul_of_nonneg_left hsum hB).trans_eq
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  unfold B
  field_simp
  ring

end UniqueCFT.Overlap
end
