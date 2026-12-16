module

public import UniqueCFT.Geometry.Roll.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A previous disk, translated to the current center, cannot cover
a point outside the current disk on the fast cap. The bound is linear
in the angular margin and uniform over all previous times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real Metric

variable {R κ s t h η θ y : ℝ} {z w : ℂ}

theorem dist_axis_sq (z : ℂ) (s : ℝ) :
    dist z (s:ℂ)^2 = ‖z‖^2 - 2*s*z.re + s^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

namespace Run

variable (g : Run R κ h)
include g

theorem remote_axis (hs : s ∈ Icc 0 h) (hz : z ∈ swept R κ s)
    (ho : live R κ s ≤ dist z (s:ℂ)) : z.re - s < κ*live R κ s := by
  obtain ⟨t,ht,he⟩ := hz
  have hu : t < s := ht.2.lt_of_ne (fun eq => ho.not_gt (eq ▸ he))
  have hi := (sq_lt_sq₀ dist_nonneg (g.pos (Icc_subset_Icc_right hs.2 ht)).le).mpr he
  have hj := (sq_le_sq₀ (g.pos hs).le dist_nonneg).mpr ho
  rw [dist_axis_sq,live_shift R κ s t] at hi
  rw [dist_axis_sq] at hj
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hu.le)
  linarith only [hi,hj,mul_nonneg (sub_nonneg.mpr g.slope_sq.le) (sq_nonneg (s-t))]

theorem remote_radius (hs : s ∈ Icc 0 h) (hy : 4*h ≤ y*R)
    (hz : z ∈ swept R κ s) :
    dist z (s:ℂ) < (1+y)*live R κ s := by
  obtain ⟨t,ht,he⟩ := hz
  have hy' : 0 ≤ y := nonneg_of_mul_nonneg_left (by linarith only [hy,g.duration]) g.initial
  have hx := dist_triangle z (t:ℂ) (s:ℂ)
  rw [dist_eq_norm (t:ℂ),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr ht.2)] at hx
  rw [live_shift R κ s t] at he
  linarith only [hx,he,hy,hs.2,ht.1,mul_le_of_le_one_left (sub_nonneg.mpr ht.2) g.slope.2.le,
    mul_le_mul_of_nonneg_left (g.radius_lower hs) hy']

theorem remote_shadow (hs : s ∈ Icc 0 h) (hy : 4*h ≤ y*R) (hθ : θ ∈ sector κ η)
    (hz : z ∈ swept R κ s) (ho : live R κ s ≤ dist z (s:ℂ)) :
    dist z (s:ℂ) < (1+y)*live R κ s ∧
      η*live R κ s ≤ dist z (mark R κ s θ) := by
  refine ⟨g.remote_radius hs hy hz,?_⟩
  have he : (mark R κ s θ).re - z.re ≤ dist z (mark R κ s θ) := by
    rw [dist_comm,dist_eq_norm,← Complex.sub_re]
    exact Complex.re_le_norm _
  change s+live R κ s*sin θ-z.re ≤ _ at he
  linarith only [he,g.remote_axis hs hz ho,mul_lt_mul_of_pos_left hθ.2 (g.pos hs)]

end Run
end UniqueCFT.Geometry.Roll.Linear
end
