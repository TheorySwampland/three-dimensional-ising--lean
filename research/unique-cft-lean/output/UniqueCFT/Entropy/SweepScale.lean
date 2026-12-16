module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A scalar comparison principle for dilation by three. Integrating over
the rectangle in logarithmic scale avoids an infinite series of positive
operators. An infimum argument rules out any negative increment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Interval Topology
variable {f : ℝ → ℝ} {R x y a b c : ℝ}

/-- Local absolute continuity on a closed ray. -/
def RayAC (f : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x y, R ≤ x → x ≤ y → AbsolutelyContinuousOnInterval f x y

private theorem RayAC.scaled_integrable (hf : RayAC f R)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hr : R ≤ c * a) :
    IntervalIntegrable (fun t => f (c*t) / t) volume a b := by
  have hcb := mul_le_mul_of_nonneg_left hab hc.le
  have hf' := (hf _ _ hr hcb).continuousOn
  rw [uIcc_of_le hcb] at hf'
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have ht : ContinuousOn (fun t => f (c*t)) (Icc a b) :=
    hf'.comp (continuous_const.mul continuous_id).continuousOn fun _ ht =>
      ⟨mul_le_mul_of_nonneg_left ht.1 hc.le, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  exact ht.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')

private theorem RayAC.ratio_integrable (hf : RayAC f R) (hr : 0 < R)
    (ha : R ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t / t) volume a b := by
  simpa only [one_mul] using hf.scaled_integrable (hr.trans_le ha) hab zero_lt_one
    (by simpa using ha)

private theorem rescale_integral (f : ℝ → ℝ) (a b : ℝ) (hc : 0 < c) :
    (∫ t in a..b, f (c*t) / t) = ∫ t in c*a..c*b, f t / t := by
  rw [← intervalIntegral.smul_integral_comp_mul_left (fun t => f t / t) c,
    smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']

/-- Integrating a dilation difference on [x,y] gives the same result
as integrating the difference of the two rescaled endpoint functions. -/
theorem RayAC.dilation_integral (hf : RayAC f R)
    (hr : 0 < R) (hx : R ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, (f (3*t) - f t) / t) =
      ∫ t in (1 : ℝ)..3, (f (y*t) - f (x*t)) / t := by
  have ha := hr.trans_le hx
  have hb := ha.trans_le hxy
  have h₁ := hf.ratio_integrable hr hx hxy
  have h₂ := hf.ratio_integrable hr (hx.trans hxy) (by linarith : y ≤ 3*y)
  have h₃ := hf.ratio_integrable hr hx (by linarith : x ≤ 3*x)
  have h₄ := hf.ratio_integrable hr (by linarith : R ≤ 3*x) (by linarith : 3*x ≤ 3*y)
  have h₅ := hf.scaled_integrable ha hxy (by norm_num : (0:ℝ) < 3) (by linarith)
  have h₆ := hf.scaled_integrable zero_lt_one (by norm_num : (1:ℝ) ≤ 3) ha (by linarith)
  have h₇ := hf.scaled_integrable zero_lt_one (by norm_num : (1:ℝ) ≤ 3) hb (by linarith)
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub h₅ h₁, intervalIntegral.integral_sub h₇ h₆,
    rescale_integral _ _ _ (by norm_num : (0:ℝ) < 3), rescale_integral _ _ _ hb,
    rescale_integral _ _ _ ha, mul_one, mul_one, mul_comm x 3, mul_comm y 3]
  linarith only [intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_add_adjacent_intervals h₃ h₄]

/-- An almost-everywhere differential inequality improves a uniform lower
bound for every forward increment by the factor (3/4) log 3. -/
theorem RayAC.improve (hf : RayAC f R) (hr : 0 < R)
    (hd : ∀ᵐ t ∂volume, R ≤ t → (3/4) * ((f (3*t) - f t) / t) ≤ deriv f t)
    (hc : ∀ x y, R ≤ x → x ≤ y → c ≤ f y - f x)
    (hx : R ≤ x) (hxy : x ≤ y) :
    3 / 4 * (c * Real.log 3) ≤ f y - f x := by
  have ha := hr.trans_le hx
  have hb := ha.trans_le hxy
  have hij : IntervalIntegrable (fun t => (f (3*t) - f t) / t) volume x y := by
    simp_rw [sub_div]
    exact (hf.scaled_integrable ha hxy (by norm_num : (0:ℝ) < 3) (by linarith)).sub
      (hf.ratio_integrable hr hx hxy)
  have h₁ : (∫ t in x..y, 3 / 4 * ((f (3*t) - f t) / t)) ≤ f y - f x := by
    rw [← (hf x y hx hxy).integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict hxy (hij.const_mul _)
      (hf x y hx hxy).intervalIntegrable_deriv
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with t ht hmem
    exact ht (hx.trans hmem.1)
  rw [intervalIntegral.integral_const_mul, hf.dilation_integral hr hx hxy] at h₁
  apply le_trans _ h₁
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 3 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h13]
    exact continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans_le ht.1).ne')
  have hj : IntervalIntegrable (fun t => (f (y*t) - f (x*t)) / t) volume 1 3 := by
    simp_rw [sub_div]
    exact (hf.scaled_integrable zero_lt_one h13 hb (by linarith)).sub
      (hf.scaled_integrable zero_lt_one h13 ha (by linarith))
  rw [show Real.log 3 = (∫ t in (1 : ℝ)..3, t⁻¹) by
    rw [integral_inv (by rw [uIcc_of_le h13]; norm_num),div_one],
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h13 (hi.const_mul c) hj
  intro t ht
  have ht' := zero_lt_one.trans_le ht.1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (hc _ _ (hx.trans (le_mul_of_one_le_right ha.le ht.1)) (mul_le_mul_of_nonneg_right hxy ht'.le))
    (inv_nonneg.mpr ht'.le)

/-- On a bounded ray profile the preceding differential inequality rules
out negative increments. -/
theorem RayAC.monotone_of_dilation (hf : RayAC f R) (hr : 0 < R)
    (hb : ∃ M, ∀ t, R ≤ t → |f t| ≤ M)
    (hd : ∀ᵐ t ∂volume, R ≤ t → (3/4) * ((f (3*t) - f t) / t) ≤ deriv f t) :
    MonotoneOn f (Ici R) := by
  let G := {z | ∃ x y, R ≤ x ∧ x ≤ y ∧ f y - f x = z}
  have hn : G.Nonempty := ⟨_,R,R,le_rfl,le_rfl,rfl⟩
  obtain ⟨M,hM⟩ := hb
  have hb' : BddBelow G := by
    refine ⟨-M-M, ?_⟩
    rintro _ ⟨x,y,hx,hxy,rfl⟩
    exact sub_le_sub (abs_le.mp (hM y (hx.trans hxy))).1 (abs_le.mp (hM x hx)).2
  have hi (x y : ℝ) (hx : R ≤ x) (hxy : x ≤ y) : sInf G ≤ f y - f x :=
    csInf_le hb' ⟨x,y,hx,hxy,rfl⟩
  have he : 3 / 4 * (sInf G * Real.log 3) ≤ sInf G := by
    apply le_csInf hn
    rintro _ ⟨x,y,hx,hxy,rfl⟩
    exact hf.improve hr hd hi hx hxy
  have hz : 0 ≤ sInf G := by
    by_contra! hneg
    have h3 : Real.log 3 < 4 / 3 := by linarith [Real.log_three_lt_d9]
    linarith only [he,mul_lt_mul_of_neg_left h3 hneg]
  intro x hx y _ hxy
  exact sub_nonneg.mp (hz.trans (hi _ _ hx hxy))

end UniqueCFT.Entropy.Sweep
end
