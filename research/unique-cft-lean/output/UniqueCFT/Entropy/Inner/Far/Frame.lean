module

public import UniqueCFT.Entropy.Inner.Far.Arm
public import UniqueCFT.Entropy.Inner.Far.Column
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The straight wings in the rotated tangent frame. The intersection
of supporting half-planes tests the whole central arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}


def along (a : ℝ) (z : ℂ) := cos a * z.re - sin a * z.im

def above (a : ℝ) (z : ℂ) := sin a * z.re + cos a * z.im

theorem rotation_along (a : ℝ) (z : ℂ) : (rotation (Circle.exp a) z).re = along a z := by
  rw [rotation_apply,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,along]
  ring

theorem rotation_above (a : ℝ) (z : ℂ) : (rotation (Circle.exp a) z).im = above a z := by
  rw [rotation_apply,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,above]
  ring

theorem along_le_norm (a : ℝ) (z : ℂ) : |along a z| ≤ ‖z‖ := by
  rw [← rotation_along]
  exact (Complex.abs_re_le_norm _).trans_eq ((rotation (Circle.exp a)).norm_map _)

theorem of_back (hx : along a z ≤ 0) (hl : ‖z‖ ≤ m*r) (hy : |above a z| < r) :
    z ∈ back m a r := by
  have hc := chord_pos hy
  have hh := (abs_le.mp ((along_le_norm a z).trans hl)).1
  rw [back,mem_preimage,mem_tube,rotation_along,rotation_above]
  exact ⟨hy,by linarith only [hc,hh],by linarith only [hc,hx]⟩

theorem of_front (hx : 0 ≤ along a z) (hl : ‖z‖ ≤ m*r) (hy : |above a z| < r) :
    z ∈ front m a r := by
  have hc := chord_pos hy
  have hh := (abs_le.mp ((along_le_norm a z).trans hl)).2
  rw [front,mem_preimage,mem_tube,rotation_along,rotation_above]
  exact ⟨hy,by linarith only [hc,hx],by linarith only [hc,hh]⟩

theorem shifted_iff (hb : β/2 ∈ Ioo 0 π) :
    z ∈ shifted β r p ↔ ∀ θ ∈ Icc 0 (β/2), above θ (align r p z) < r := by
  rw [shifted,mem_ofPred_eq,Shoulder.mem_left_iff_support _ _ hb]
  have he (θ : ℝ) : Shoulder.support r θ (z - up p) = above θ (align r p z) := by
    simp only [Shoulder.support,above,align,up,Complex.sub_re,Complex.sub_im]
    ring
  simp only [he]

theorem quadrant_above (hx : 0 ≤ z.re) (hy : 0 ≤ z.im)
    (ha : a ∈ Icc 0 (π/2)) : 0 ≤ above a z :=
  add_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ha.1
    (ha.2.trans (half_le_self pi_pos.le))) hx)
    (mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith only [ha.1,pi_pos],ha.2⟩) hy)

theorem polar_forward (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) (ha : a ∈ Icc 0 (π/2))
    (hs : ∀ θ ∈ Icc 0 a, above θ z < r) (hz : r ≤ ‖z‖) : 0 ≤ along a z := by
  by_contra! h
  have hc : Continuous (fun φ => along φ z) := by unfold along; fun_prop
  have h₀ : 0 ≤ along 0 z := by simpa only [along,cos_zero,sin_zero,one_mul,zero_mul,sub_zero] using hx
  obtain ⟨φ,hφ,he⟩ := intermediate_value_Icc' ha.1 hc.continuousOn ⟨h.le,h₀⟩
  have hp := quadrant_above hx hy ⟨hφ.1,hφ.2.trans ha.2⟩
  have he' : above φ z = ‖z‖ := by
    rw [← sq_eq_sq₀ hp (norm_nonneg _),← (rotation (Circle.exp φ)).norm_map z,
      Complex.sq_norm,Complex.normSq_apply,rotation_along,rotation_above]
    change along φ z = 0 at he
    rw [he]
    ring
  exact (hs φ hφ).not_ge (hz.trans_eq he'.symm)

theorem front_of_support (hm : 0 ≤ m) (hr : 0 ≤ r) (hl : ‖z‖ ≤ m*r)
    (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) (ha : a ∈ Icc 0 (π/2))
    (hs : ∀ θ ∈ Icc 0 a, above θ z < r) :
    z ∈ front m a r := by
  rcases lt_or_ge ‖z‖ r with hz|hz
  · exact ball_front hm a hr (by rwa [mem_ball,dist_zero_right])
  exact of_front (polar_forward hx hy ha hs hz) hl
    (by rw [abs_of_nonneg (quadrant_above hx hy ha)]; exact hs a ⟨ha.1,le_rfl⟩)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
