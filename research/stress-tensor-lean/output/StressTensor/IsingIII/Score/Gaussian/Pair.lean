module

public import StressTensor.IsingIII.Score.Gaussian.Main
public import StressTensor.IsingIII.Score.Family.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Exponential bounds for paired magnetic readings. Both lists have
linear Laplace control. The two lists can be dependent, and each product
is centered with respect to the law in use. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open ProbabilityTheory MeasureTheory Filter

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
  {X Y : Fin m → Ω → ℝ} {B : ℝ}

private theorem product_sum_exp (x y : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r * ∑ i, |x i * y i|) ≤
      Real.exp (r * ∑ i, x i ^ 2) + Real.exp (r * ∑ i, y i ^ 2) := by
  have h : 2 * ∑ i, |x i * y i| ≤ (∑ i, x i ^ 2) + ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq_abs, abs_mul, mul_assoc] using two_mul_le_add_sq |x i| |y i|
  rcases le_total (∑ i, x i ^ 2) (∑ i, y i ^ 2) with hxy | hyx
  · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hr)
  refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hr)

private theorem average_abs_le (hm : (0 : ℝ) < m) (h : Controlled ρ X Y B) (ω : Ω) :
    |average ρ X Y ω| ≤ B + (m : ℝ)⁻¹ * ∑ i, |X i ω * Y i ω| := by
  rw [average, abs_mul, abs_of_pos (inv_pos.mpr hm)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr hm.le)).trans ?_
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ i, (|X i ω * Y i ω| + B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      exact Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add le_rfl (h.means i))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hm.ne', add_comm]

/-- In large enough dimension, the centered average admits a uniform
exponential moment at a prescribed rate. Each individual product also
admits an exponential moment at a possibly smaller rate. -/
theorem gaussian_pair (B t : ℝ) (hB : 0 < B) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] (X Y : Fin m → Ω → ℝ),
      Controlled ρ X Y B →
      Integrable (fun ω => Real.exp (t * |average ρ X Y ω|)) ρ ∧
      (∫ ω, Real.exp (t * |average ρ X Y ω|) ∂ρ) ≤ C ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ Integrable (fun ω => Real.exp (r * |X i ω * Y i ω|)) ρ := by
  obtain ⟨C, hC, hsq⟩ := gaussian_square B t hB ht
  refine ⟨Real.exp (t * B) * (C + C), by positivity, ?_⟩
  filter_upwards [hsq, eventually_gt_atTop 0] with m hsq' hm
  intro Ω _ ρ _ X Y h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : 0 < t / m := div_pos ht hm'
  obtain ⟨hiX, hX⟩ := hsq' ρ X h.measurable_left h.laplace_left
  obtain ⟨hiY, hY⟩ := hsq' ρ Y h.measurable_right h.laplace_right
  let F (ω : Ω) := Real.exp (t / m * ∑ i, |X i ω * Y i ω|)
  have hmXY (i : Fin m) : Measurable (fun ω => X i ω * Y i ω) :=
    (h.measurable_left i).mul (h.measurable_right i)
  have hF : Measurable F :=
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (hmXY i).abs)).exp
  have hle (ω : Ω) : F ω ≤ Real.exp (t / m * ∑ i, X i ω ^ 2) +
      Real.exp (t / m * ∑ i, Y i ω ^ 2) :=
    product_sum_exp (fun i => X i ω) (fun i => Y i ω) hr.le
  have hiF : Integrable F ρ := by
    apply (hiX.add hiY).mono' hF.aestronglyMeasurable
    exact .of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω
  have hCF : (∫ ω, F ω ∂ρ) ≤ C + C := by
    refine (integral_mono hiF (hiX.add hiY) hle).trans ?_
    simp only [Pi.add_apply, integral_add hiX hiY]
    exact add_le_add hX hY
  have he (ω : Ω) : Real.exp (t * |average ρ X Y ω|) ≤ Real.exp (t * B) * F ω := by
    unfold F
    rw [← Real.exp_add, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (average_abs_le hm' h ω) ht.le).trans_eq
      (by rw [mul_add, ← mul_assoc t, ← div_eq_mul_inv])
  have hma : Measurable (average ρ X Y) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (hmXY i).sub measurable_const)
  have hi : Integrable (fun ω => Real.exp (t * |average ρ X Y ω|)) ρ := by
    apply (hiF.const_mul (Real.exp (t * B))).mono'
      (measurable_const.mul hma.abs).exp.aestronglyMeasurable
    exact .of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact he ω
  refine ⟨hi, ?_, ?_⟩
  · refine (integral_mono hi (hiF.const_mul _) he).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hCF (Real.exp_pos _).le
  intro i
  refine ⟨t / m, hr, hiF.mono' (measurable_const.mul (hmXY i).abs).exp.aestronglyMeasurable ?_⟩
  refine .of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |X j ω * Y j ω|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) hr.le

end StressTensor.IsingIII.Score
end
