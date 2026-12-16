module

public import UniqueCFT.Geometry.Roll.ExteriorRear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The inverse map sends a unit disk to a disk whose radius is
strictly smaller whenever the center lies in the left half-plane.
We retain the common positive scaling factor in the center and
radius to avoid coordinate division. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

def weight (x : ℝ) (c : ℂ) := 1-x^2-2*x*c.re+x^2*‖c‖^2

def shifted (x : ℝ) (c : ℂ) : ℂ :=
  ⟨(1+x^2)*c.re-x*‖c‖^2,(1-x^2)*c.im⟩

variable {x d θ : ℝ} {z c : ℂ}

theorem weight_lt (hx : 0 < x) (hc : c.re < 0) : 1-x^2 < weight x c := by
  unfold weight
  linarith only [mul_neg_of_pos_of_neg hx hc,mul_nonneg (sq_nonneg x) (sq_nonneg ‖c‖)]

theorem weight_pos (hx : x ∈ Ioo 0 1) (hc : c.re < 0) : 0 < weight x c :=
  (unit_gap (by rw [abs_of_pos hx.1]; exact hx.2 : |x| < 1)).trans (weight_lt hx.1 hc)

theorem shifted_sq (x : ℝ) (c : ℂ) :
    ‖shifted x c‖^2 = weight x c * (‖c‖^2-2*x*c.re-(1-x^2)) + (1-x^2)^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,shifted,weight]
  ring

theorem shifted_orbit (x d θ : ℝ) :
    let c := center d θ
    ‖shifted x c‖^2 = 2*d*(shifted x c).im*weight x c + (weight x c-(1-x^2))^2 := by
  dsimp only
  rw [shifted_sq,weight,shifted,center_sq]
  ring

theorem dist_expand (z c : ℂ) :
    dist z c ^ 2 = ‖z‖^2 - 2*(z.re*c.re + z.im*c.im) + ‖c‖^2 := by
  rw [dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

private theorem mapped (h : (1+x*z : ℂ) ≠ 0) (c : ℂ) :
    (dist (g x z) c ^ 2 - 1)*den x z =
      weight x c * ‖z‖^2 - 2*(z.re*(shifted x c).re + z.im*(shifted x c).im)
        + (‖c‖^2-2*x*c.re-(1-x^2)) := by
  rw [dist_expand]
  simp only [weight,shifted]
  linear_combination g_defect h - 2*c.re * g_re h - 2*c.im * g_im h +
    ‖c‖^2 * den_formula x z

private theorem scaled (D : ℝ) (z a : ℂ) :
    dist (D • z) a ^ 2 =
      D*(D*‖z‖^2 - 2*(z.re*a.re+z.im*a.im)) + ‖a‖^2 := by
  rw [dist_expand,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,smul_eq_mul]
  ring

theorem shifted_ball (hx : x ∈ Ioo 0 1) (hc : c.re < 0)
    (hz : dist z c ≤ 1) (h : (1+(-x:ℝ)*z : ℂ) ≠ 0) :
    dist (weight x c • g (-x) z) (shifted x c) ≤ 1-x^2 := by
  have hu : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hm : |(-x)| < 1 := by rwa [abs_neg]
  have hi := g_inv_den hm h
  have hi' := g_inv hm h
  rw [neg_neg] at hi hi'
  have he := mapped hi c
  rw [hi'] at he
  have hh := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (show dist z c ^ 2 ≤ 1 by
      simpa only [one_pow] using pow_le_pow_left₀ dist_nonneg hz 2)) (den_pos hi).le
  rw [he] at hh
  rw [← sq_le_sq₀ dist_nonneg (unit_gap hu).le,scaled,shifted_sq]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (weight_pos hx hc).le hh]

end UniqueCFT.Geometry.Roll
end
