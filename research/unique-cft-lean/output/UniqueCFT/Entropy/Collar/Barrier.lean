module

public import UniqueCFT.Entropy.Collar.Aligned
public import UniqueCFT.Entropy.Collar.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The distant part of the rear wing misses the two radial cutting
lines. The old disk supplies the sign before the small displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Real Metric Roll.Linear UniqueCFT.Entropy.Sweep ArcLoop
open scoped ComplexConjugate

variable {R b δ d r ψ θ h s : ℝ} {v z : ℂ} {i : Bool}

private theorem rear_left (hr : 0 < r) (hd : 3*r/2 ≤ d)
    (hθ : θ ∈ Icc 0 (π/2)) (hx : r ≤ ‖v‖)
    (hz : dist v (Roll.center d θ) < r) : v.re < 0 := by
  have hh := (sq_lt_sq₀ dist_nonneg hr.le).mpr hz
  have hd' : 0 < d := by linarith only [hr,hd]
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self pi_pos.le))
  have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hθ.1,hθ.2⟩
  by_contra! hn
  rcases le_total v.im d with hy|hy
  · rw [Roll.dist_center_sq] at hh
    have ha := add_nonneg (mul_nonneg hn hs)
      (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (cos_le_one θ)))
    linarith only [hh,(sq_le_sq₀ hr.le (norm_nonneg _)).mpr hx,mul_nonneg hd'.le ha]
  have ha := pow_le_pow_left₀ (mul_nonneg hd'.le hs)
    (show d*sin θ ≤ v.re - -(d*sin θ) by linarith only [hn]) 2
  have hb := pow_le_pow_left₀ (mul_nonneg hd'.le hc)
    (show d*cos θ ≤ v.im - d*(1-cos θ) by linarith only [hy]) 2
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hh
  simp only [Roll.center] at hh
  linarith only [hh,ha,hb,congrArg (fun x => d^2*x) (sin_sq_add_cos_sq θ),
    (sq_le_sq₀ hr.le hd'.le).mpr (by linarith only [hr,hd])]

private theorem old_side (hr : 0 < r) (hd : 3*r/2 ≤ d)
    (hψ : ψ ≤ π/2) (hx : r ≤ ‖v‖) (hv : v ∈ trail i d r ψ) : v.re < 0 := by
  obtain ⟨θ,hθ,hv⟩ := hv
  have hh : r ≤ ‖if i then v else conj v‖ := by split <;> simpa
  have he := rear_left hr hd ⟨hθ.1,hθ.2.trans hψ⟩ hh hv
  cases i <;> simpa using he

private theorem project (a γ s : ℝ) (z : ℂ) :
    let w := rotation (Circle.exp (a+γ)) (z+(s:ℂ))
    cos γ*w.re + sin γ*w.im = (rotation (Circle.exp a) z).re + cos a*s := by
  dsimp only
  simp only [rotation_apply,Circle.exp_add,Circle.coe_mul,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linarith only [congrArg (fun y => cos a*(z.re+s)*y) (sin_sq_add_cos_sq γ),
    congrArg (fun y => sin a*z.im*y) (sin_sq_add_cos_sq γ)]

theorem barrier (g : Valid b δ) (hh : Run R (slope b δ) h)
    (hu : h ≤ R*sin (tilt δ)^2/64) (hs : s ∈ Icc 0 h)
    (hd : 3*live R (slope b δ) s/2 ≤ d) (hψ : ψ ≤ π/2)
    (hz : z ∈ aligned i (axis b) d (live R (slope b δ) s) ψ)
    (hn : z+(s:ℂ) ∉ Roll.Linear.swept R (slope b δ) s) :
    let w := rotation (Circle.exp (axis b+tilt δ)) (z+(s:ℂ))
    w.im ≤ R/2 ∨ w.re ≤ -(R*sin (tilt δ)/8) := by
  let w := rotation (Circle.exp (axis b+tilt δ)) (z+(s:ℂ))
  have hp : live R (slope b δ) s ≤ ‖rotation (Circle.exp (axis b)) z‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact le_of_not_gt fun he => hn (current_disk hs.1
      (by rwa [mem_ball,dist_eq_norm,add_sub_cancel_right]))
  have hl := old_side (hh.pos hs) hd hψ hp hz
  have hk := g.shift_pos
  have hc := mul_pos hh.initial hk
  have hm := mul_le_mul_of_nonneg_left
    (show sin (tilt δ)^2 ≤ sin (tilt δ) by
      rw [sq]; exact mul_le_of_le_one_right hk.le (sin_le_one _)) hh.initial.le
  have he : cos (tilt δ)*w.re + sin (tilt δ)*w.im =
      (rotation (Circle.exp (axis b)) z).re + cos (axis b)*s := project _ _ _ _
  apply or_iff_not_imp_left.mpr
  intro hn'
  have hy : R/2 < w.im := lt_of_not_ge hn'
  have hx : cos (tilt δ)*w.re ≤ -(R*sin (tilt δ)/8) := by
    linarith only [hl,hm,hc,he,hu,hs.2,mul_le_of_le_one_left hs.1 (cos_le_one (axis b)),
      mul_lt_mul_of_pos_left hy hk]
  have hx' : w.re ≤ 0 := by
    by_contra! hh'
    linarith only [hx,hc,mul_nonneg g.shift_cos hh'.le]
  have hh' := mul_le_mul_of_nonpos_right (cos_le_one (tilt δ)) hx'
  rw [one_mul] at hh'
  exact hh'.trans hx

end UniqueCFT.Geometry.Collar.Probe
end
