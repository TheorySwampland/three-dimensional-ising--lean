module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates of oriented circle arcs in a plane. A right normal has
coordinates (sin θ, cos θ), with arc tangent (cos θ, −sin θ).
The local coordinate θ = arcsin u is used on the upper semicircle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Real
open scoped Topology

/-- Horizontal and vertical Euclidean coordinates. -/
abbrev Plane := ℝ × ℝ

/-- Unit normal at angle θ from the positive vertical axis. -/
def normal (θ : ℝ) : Plane := (sin θ, cos θ)

/-- Clockwise quarter turn of the normal. -/
def tangent (u : Plane) : Plane := (u.2, -u.1)

/-- Euclidean product, expressed in the coordinates of the plane. -/
def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean length. -/
def square (u : Plane) : ℝ := dot u u

/-- The tangential arm of a force through p with normal u. -/
def arm (p u : Plane) : ℝ := dot p (tangent u)

/-- Angle chart on the upper semicircle. -/
def angle (u : Plane) : ℝ := arcsin u.1

@[simp] theorem normal_zero : normal 0 = (0, 1) := by simp [normal]

@[simp] theorem square_normal (θ : ℝ) : square (normal θ) = 1 := by
  simpa only [square, dot, normal, sq] using sin_sq_add_cos_sq θ

theorem arm_normal (θ φ : ℝ) : arm (normal θ) (normal φ) = sin (θ - φ) := by
  rw [sin_sub]
  simp only [arm, dot, tangent, normal]
  ring

theorem normal_angle {u : Plane} (hu : square u = 1) (hv : 0 ≤ u.2) :
    normal (angle u) = u := by
  have he : u.1 ^ 2 + u.2 ^ 2 = 1 := by simpa only [square, dot, sq] using hu
  ext
  · exact sin_arcsin (by nlinarith [sq_nonneg u.2]) (by nlinarith [sq_nonneg u.2])
  · change cos (arcsin u.1) = u.2
    rw [cos_arcsin, show 1 - u.1 ^ 2 = u.2 ^ 2 by linarith, sqrt_sq hv]

theorem sin_eq_mul_sinc (z : ℝ) : sin z = z * sinc z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]

/-- A family of unit normals near the top of the circle. The horizontal
slope at zero also gives the right derivative of the angle. -/
structure NormalSlope (u : ℝ → Plane) (v : ℝ) : Prop where
  unit : ∀ᶠ a in 𝓝[>] (0 : ℝ), square (u a) = 1
  horizontal : Tendsto (fun a => (u a).1 / a) (𝓝[>] 0) (𝓝 v)
  vertical : Tendsto (fun a => (u a).2) (𝓝[>] 0) (𝓝 1)

variable {u w : ℝ → Plane} {v t : ℝ}

theorem normal_slope (v : ℝ) : NormalSlope (fun a => normal (v * a)) v := by
  have h : Tendsto (fun a : ℝ => v * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := v)).mul
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  refine ⟨Eventually.of_forall fun _ => square_normal _, ?_, ?_⟩
  · have hs : Tendsto (fun a : ℝ => v * sinc (v * a)) (𝓝[>] 0) (𝓝 v) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := v)).mul ((continuous_sinc.tendsto _).comp h)
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    change v * sinc (v * a) = sin (v * a) / a
    rw [sin_eq_mul_sinc]
    field_simp
  · simpa [Function.comp_def, normal] using (continuous_cos.tendsto _).comp h

theorem NormalSlope.fst (h : NormalSlope u v) :
    Tendsto (fun a => (u a).1) (𝓝[>] 0) (𝓝 0) := by
  have he := h.horizontal.mul (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact div_mul_cancel₀ _ ha.ne'

theorem NormalSlope.chart (h : NormalSlope u v) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), normal (angle (u a)) = u a := by
  filter_upwards [h.unit, h.vertical.eventually (lt_mem_nhds zero_lt_one)] with a hu hv
  exact normal_angle hu hv.le

theorem NormalSlope.angle_zero (h : NormalSlope u v) :
    Tendsto (fun a => angle (u a)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, angle, arcsin_zero] using
    (continuous_arcsin.tendsto _).comp h.fst

theorem NormalSlope.angle_ratio (h : NormalSlope u v) :
    Tendsto (fun a => angle (u a) / a) (𝓝[>] 0) (𝓝 v) := by
  have hs : Tendsto (fun a => sinc (angle (u a))) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto _).comp h.angle_zero
  have ht := h.horizontal.div hs one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [h.chart, hs.eventually_ne one_ne_zero] with a hu hn
  have he : sin (angle (u a)) = (u a).1 := congrArg Prod.fst hu
  rw [sin_eq_mul_sinc] at he
  exact (show (u a).1 / a / sinc (angle (u a)) = angle (u a) / a by
    rw [← he, div_right_comm, mul_div_cancel_right₀ _ hn])

theorem NormalSlope.arm_ratio (hu : NormalSlope u v) (hw : NormalSlope w t) :
    Tendsto (fun a => arm (u a) (w a) / a) (𝓝[>] 0) (𝓝 (v - t)) := by
  have h := (hu.horizontal.mul hw.vertical).sub (hw.horizontal.mul hu.vertical)
  rw [mul_one, mul_one] at h
  apply h.congr
  intro a
  simp only [arm, dot, tangent, div_eq_mul_inv]
  ring

end UniqueCFT.Geometry
end
