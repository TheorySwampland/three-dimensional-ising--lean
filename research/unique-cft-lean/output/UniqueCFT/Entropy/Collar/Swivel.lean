module

public import UniqueCFT.Entropy.Collar.Short
public import UniqueCFT.Geometry.Collar.Across
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common frame for the two radial cuts. One ray is at the marked
contact and the other lies beyond the positive-speed arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Metric Real UniqueCFT.Entropy.Sweep

def guide (b : ℝ) := √(1-(8*b)^2)

def swivel (b : ℝ) := Circle.exp (-(arccos (8*b)))

def cross (b : ℝ) (z : ℂ) := Band.across (guide b) (8*b) (rotation (swivel b) z)

theorem continuous_cross (b : ℝ) : Continuous (cross b) := by
  have hh := (rotation (swivel b)).continuous
  unfold cross Band.across
  fun_prop

variable {R b δ h : ℝ} {z : ℂ}

namespace Valid

variable (g : Valid b δ)
include g

theorem sector_frame : Band.Sector (guide b) (8*b) := by
  have hx := pow_le_pow_left₀ g.range.1 g.range.2 2
  have hh : 0 < 1-(8*b)^2 := by linarith only [hx]
  exact ⟨Real.sqrt_pos.mpr hh,by linarith only [g.width.1],
    by rw [guide,sq_sqrt hh.le,sub_add_cancel]⟩

theorem guide_lower : 3/4 ≤ guide b := by
  have h₁ := pow_le_pow_left₀ g.range.1 g.range.2 2
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/4) g.sector_frame.horizontal.le]
  linarith only [h₁,g.sector_frame.unit]

theorem cross_eq (z : ℂ) :
    cross b z = max (-z.re) ((1-2*(8*b)^2)*z.re-2*guide b*(8*b)*z.im) := by
  have hr : (swivel b : ℂ).re = 8*b := by
    simp only [swivel,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,cos_neg]
    exact cos_arccos (by linarith only [g.range.1]) (by linarith only [g.range.2])
  have hi : (swivel b : ℂ).im = -guide b := by
    simp only [swivel,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,sin_neg,sin_arccos,guide]
  rw [cross,Band.across,rotation_apply,Complex.mul_re,Complex.mul_im,hr,hi,abs_eq_max_neg,
    mul_max_of_nonneg _ _ g.sector_frame.horizontal.le,← max_sub_sub_right]
  have hh := congrArg (fun x => x*z.re) g.sector_frame.unit
  congr 1 <;> linarith only [hh]

theorem rear_sign (hR : 0 < R) (hz : z ∈ reserve R b δ) : 0 < cross b z := by
  rw [g.cross_eq]
  rcases lt_or_ge z.re 0 with hx|hx
  · exact lt_max_of_lt_left (neg_pos.mpr hx)
  have hy : z.im ≤ R/2 :=
    hz.2.2.2.resolve_right (by linarith only [hx,mul_pos hR g.shift_pos])
  have hh : 1/2 ≤ 1-2*(8*b)^2 := by
    linarith only [pow_le_pow_left₀ g.range.1 g.range.2 2]
  apply lt_max_of_lt_right
  have hl := mul_le_mul_of_nonneg_right hh hx
  rcases lt_or_ge z.im 0 with hi|hi
  · have he := mul_neg_of_pos_of_neg (mul_pos
      (mul_pos two_pos g.sector_frame.horizontal) g.sector_frame.vertical) hi
    linarith only [he,hl,hx]
  have he : R/2 ≤ z.re := by
    have h₁ := pow_le_pow_left₀ hR.le hz.1 2
    rw [Complex.sq_norm,Complex.normSq_apply] at h₁
    rw [← sq_le_sq₀ (half_pos hR).le hx]
    linarith only [h₁,pow_le_pow_left₀ hi hy 2,sq_nonneg R]
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul g.sector_frame.t_le g.range.2 g.range.1 zero_le_one) hi
  linarith only [hl,he,hv,hR,hy]

theorem front_sign (hR : 0 < R) (hx : 0 < z.re)
    (hg : Chart.gap R z ≤ 6*b*R*z.re) : cross b z < 0 := by
  rw [g.cross_eq,max_lt_iff]
  refine ⟨neg_neg_of_pos hx,?_⟩
  have hh : z.re ≤ 6*b*R := by
    apply le_of_mul_le_mul_right _ hx
    unfold Chart.gap at hg
    linarith only [hg,sq_nonneg (z.im-R)]
  have hp := mul_pos g.width.1 hR
  have h₁ : 6*b*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right g.width.2 hR.le,hR]
  have h₂ := mul_le_mul h₁ (hh.trans h₁) hx.le (by linarith only [hR] : (0:ℝ) ≤ R/4)
  have hy : 3*R/4 ≤ z.im := by
    have hv : |z.im-R| ≤ R/4 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by linarith only [hR] : (0:ℝ) ≤ R/4),sq_abs]
      unfold Chart.gap at hg
      linarith only [hg,h₂,sq_nonneg z.re]
    linarith only [(abs_le.mp hv).1]
  have hl := mul_le_mul g.guide_lower hy (by linarith only [hR])
    g.sector_frame.horizontal.le
  linarith only [mul_le_mul_of_nonneg_left hl g.width.1.le,hh,hp,
    mul_nonneg (sq_nonneg (8*b)) hx.le]

end Valid
end UniqueCFT.Geometry.Collar.Probe
end
