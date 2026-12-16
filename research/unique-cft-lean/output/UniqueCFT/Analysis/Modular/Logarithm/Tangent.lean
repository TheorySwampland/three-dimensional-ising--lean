module

public import UniqueCFT.Analysis.Modular.Logarithm.Secant
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Tangency of the complex modular vector at the lower edge. The
squared displacement is little-o of the vertical increment, also
along paths whose real displacement has zero derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter MeasureTheory Set Complex Borchers
open UniqueCFT.Modular.Inclusion
open scoped Topology Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

theorem double_pos : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hh.const_mul 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos zero_lt_two ht

theorem small_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ π := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds Real.pi_pos)] with t ht hu
  exact ⟨ht,le_of_lt hu⟩

theorem norm_power_laplace (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) :
    (‖x‖ ^ 2 - ‖power S x z‖ ^ 2) / (2 * z.im) = laplace S x (2 * z.im) := by
  rw [norm_power_integral h hz, laplace_eq h (mul_nonneg zero_le_two hz.1)
    (mul_le_mul_of_nonneg_left hz.2 zero_le_two)]

theorem power_shift (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) (t : ℝ) :
    power S x (z + t) = motion S t (power S x z) := by
  have hw : z + t ∈ strip := by simpa [strip] using! hz
  exact tendsto_nhds_unique (power_tendsto h hw)
    (((motion S t).continuous.continuousAt.tendsto.comp (power_tendsto h hz)).congr fun n =>
      (orbit_add S t z (UniqueCFT.Modular.Inclusion.factor S n x)).symm)

private theorem re_power (h : Graph S x y) {t : ℝ} (ht : 0 < t) (hp : t ≤ π) :
    (‖x‖ ^ 2 - (⟪x, power S x (t*I)⟫_ℂ).re) / t = laplace S x t := by
  have hz : (t:ℂ)*I ∈ strip := by simpa [strip] using And.intro ht.le hp
  rw [inner_power_integral h hz, laplace_eq h ht.le (hp.trans (by linarith [Real.pi_pos]))]
  have he (a : ℝ) : Complex.exp ((t:ℂ) * I * (I * (a:ℂ))) = (Real.exp (-t * a) : ℂ) := by
    rw [mul_assoc, ← mul_assoc I, I_mul_I, ofReal_exp, ofReal_mul, ofReal_neg]
    congr 1
    ring
  simp only [he, integral_complex_ofReal, ofReal_re]

theorem power_vertical_tangent (h : Graph S x y)
    (hi : IntegrableOn (gap S x) (Ioi 0)) :
    Tendsto (fun t : ℝ => ‖power S x (t * I) - x‖ ^ 2 / (2*t)) (𝓝[>] 0) (𝓝 0) := by
  have ht := laplace_tendsto h hi
  have hh := ht.sub (ht.comp double_pos)
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [small_pos] with t ht
  obtain ⟨h₁,h₂⟩ := ht
  have hz : (t:ℂ)*I ∈ strip := by simpa [strip] using And.intro h₁.le h₂
  have he := norm_power_laplace h hz
  simp only [mul_im, I_im, mul_one, ofReal_re, ofReal_im, I_re, mul_zero, add_zero] at he
  change laplace S x t - laplace S x (2*t) = _
  rw [← he, ← re_power h h₁ h₂, norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
  change _ = (‖x‖^2 - 2 * (⟪x,power S x (t*I)⟫_ℂ).re + _) / _
  field_simp
  ring

private theorem horizontal_tangent (hi : IntegrableOn (gap S x) (Ioi 0))
    {r : ℝ → ℝ} (h₀ : r 0 = 0) (hr : HasDerivAt r 0 0) :
    Tendsto (fun t : ℝ => ‖motion S (r t) x - x‖ ^ 2 / (2*t)) (𝓝[>] 0) (𝓝 0) := by
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_motion S x hi).scomp_of_eq 0 hr h₀.symm)
  simp only [zero_smul, map_zero] at hd
  have ht := hd.tendsto_slope_zero_right.neg
  rw [neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0 < t at h
  simp only [Function.comp_apply, zero_add, h₀, motion_zero,
    smul_eq_mul, Complex.reCLM_apply]
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x,
    norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (motion S _).norm_map]
  change _ = (‖x‖^2 - 2 * (⟪x,motion S (r t) x⟫_ℂ).re + ‖x‖^2) / _
  field_simp
  ring

/-- A tangential real perturbation does not alter the first-order
squared displacement of a graph vector. -/
theorem power_tangent (h : Graph S x y) (hi : IntegrableOn (gap S x) (Ioi 0))
    {z : ℝ → ℂ} (hz : ∀ t, (z t).im = t)
    (h₀ : (z 0).re = 0) (hr : HasDerivAt (fun t => (z t).re) 0 0) :
    Tendsto (fun t : ℝ => ‖power S x (z t) - x‖^2 / (2*t)) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((power_vertical_tangent h hi).add (horizontal_tangent hi h₀ hr)).const_mul 2
  rw [zero_add, mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [small_pos] with t h
    exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two h.1.le)
  filter_upwards [small_pos] with t ht
  obtain ⟨hp,hπ⟩ := ht
  have hv : (t:ℂ)*I ∈ strip := by simpa [strip] using And.intro hp.le hπ
  have he : (t:ℂ)*I + (z t).re = z t := by
    rw [add_comm]
    simpa only [hz] using re_add_im (z t)
  have ha := power_shift h hv (z t).re
  rw [he] at ha
  rw [ha, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let V := motion S (z t).re
  have hu : ‖V (power S x (t*I)) - x‖ ≤ ‖power S x (t*I) - x‖ + ‖V x - x‖ := by
    simpa only [dist_eq_norm, ← map_sub, V.norm_map] using
      dist_triangle (V (power S x (t*I))) (V x) x
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,
    sq_nonneg (‖power S x (t*I) - x‖ - ‖V x - x‖)]

end UniqueCFT.Modular.Logarithm
end
