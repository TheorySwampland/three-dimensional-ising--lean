module

public import UniqueCFT.Conformal.Pressure.Split.Phase
public import UniqueCFT.Conformal.Pressure.Average.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrating the phase estimate on a short real interval bounds the
energy of the two intermediate averages by those of the endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
namespace Square

variable (p : Square M v) (h : HST M Ω U A)

include h

theorem integral_bound {s c d : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : ∀ t ∈ Icc 0 s, ‖U t v - v‖ ≤ c)
    (hw : ∀ t ∈ Icc 0 s, ‖U t p.w - p.w‖ ≤ c)
    (hb : ∀ t ∈ Icc 0 s, ‖U t p.b - p.b‖ ≤ d) :
    rightEnergy U s p.a + rightEnergy U s p.b ≤
      rightEnergy U s v + rightEnergy U s p.w + (2 / s) * (c * d + d * c + c * c) := by
  let f := fun (x : H) (t : ℝ) => (⟪x,U t x⟫_ℂ).im
  have hi (x : H) : IntervalIntegrable (f x) volume 0 s :=
    (Complex.continuous_im.comp (continuous_const.inner (h.continuous x))).intervalIntegrable _ _
  have he : ‖∫ t in (0:ℝ)..s, (f p.a t + f p.b t - (f v t + f p.w t))‖ ≤
      (c * d + d * c + c * c) * |s - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hs.le] at ht
    have hm : t ∈ Icc 0 s := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    exact (p.phase_error (U t) (h.half t hm.1)).trans (add_le_add (add_le_add
      (mul_le_mul (hw t hm) (hb t hm) (norm_nonneg _) hc)
      (mul_le_mul (hb t hm) (hv t hm) (norm_nonneg _) hd))
      (mul_le_mul (hw t hm) (hv t hm) (norm_nonneg _) hc))
  rw [intervalIntegral.integral_sub ((hi p.a).add (hi p.b)) ((hi v).add (hi p.w)),
    intervalIntegral.integral_add (hi p.a) (hi p.b), intervalIntegral.integral_add (hi v) (hi p.w),
    Real.norm_eq_abs, sub_zero, abs_of_pos hs] at he
  have hy := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) he) (show 0 ≤ 2/s^2 by positivity)
  rw [mul_sub, mul_add, mul_add, ← mul_assoc, mul_comm (2 / s^2) (c*d+d*c+c*c),
    mul_assoc, show 2 / s^2 * s = 2 / s by field_simp, mul_comm _ (2 / s)] at hy
  exact sub_le_iff_le_add'.mp hy

/-- A scalar bound for use at each smaller scale. -/
theorem short_bound {s k d : ℝ} (hs : 0 < s) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hv : ∀ t ∈ Icc 0 s, ‖U t v - v‖ ≤ k * Real.sqrt s)
    (hw : ∀ t ∈ Icc 0 s, ‖U t p.w - p.w‖ ≤ k * Real.sqrt s)
    (hb : ∀ t ∈ Icc 0 s, ‖U t p.b - p.b‖ ≤ d) :
    rightEnergy U s p.a + rightEnergy U s p.b ≤
      rightEnergy U s v + rightEnergy U s p.w + 2 * k^2 + 4 * k * d / Real.sqrt s := by
  apply (p.integral_bound h hs (by positivity) hd hv hw hb).trans_eq
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [add_assoc _ (2 * k^2), ← Real.sq_sqrt hs.le]
  rw [Real.sqrt_sq hr.le]
  field_simp
  ring

end Square
end UniqueCFT.Entropy.Pressure
end

