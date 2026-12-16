module

public import UniqueCFT.Entropy.Splice.Inward.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The center of the small excluded region lies above the common
tangent and strictly between the two vertical circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Set Real Metric Anchor

def origin (r b : ℝ) : ℂ := ⟨2*b*r,b*r⟩

def lift (r b k : ℝ) (z : ℂ) := k • z - (k-1) • origin r b

theorem lift_inverse {k : ℝ} (hk : k ≠ 0) (r b : ℝ) (z : ℂ) :
    lift r b k⁻¹ (lift r b k z) = z := by
  rw [lift,lift,smul_sub,inv_smul_smul₀ hk,smul_smul,
    show k⁻¹*(k-1) = -(k⁻¹-1) by rw [mul_sub,mul_one,inv_mul_cancel₀ hk]; ring,neg_smul]
  abel

theorem lift_re (r b k : ℝ) (z : ℂ) :
    (lift r b k z).re = k*z.re + (1-k)*(2*(b*r)) := by
  simp only [lift,origin,Complex.sub_re,Complex.smul_re,smul_eq_mul]
  ring

theorem lift_im (r b k : ℝ) (z : ℂ) :
    (lift r b k z).im = k*z.im + (1-k)*(b*r) := by
  simp only [lift,origin,Complex.sub_im,Complex.smul_im,smul_eq_mul]
  ring

theorem lift_sq (r b k : ℝ) (z : ℂ) :
    ‖lift r b k z‖^2 = k*‖z‖^2 + (1-k)*(5*(b*r)^2)
      - k*(1-k)*dist z (origin r b)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply,Complex.normSq_apply,lift_re,lift_im,Complex.sub_re,Complex.sub_im]
  simp only [origin]
  ring

namespace Track

variable (p : Track) {k : ℝ} {z : ℂ}

theorem origin_norm : ‖origin p.r p.b‖ ≤ 3*(p.b*p.r) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [origin,abs_of_pos (mul_pos (mul_pos two_pos p.pos) p.rad),abs_of_pos p.length]
  linarith only

theorem origin_distance : dist (origin p.r p.b) (pole p.r) ≤ 3*p.r := by
  have he : ‖pole p.r‖ = p.r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) p.rad.le,Complex.sq_norm,Complex.normSq_apply]
    simp [pole,sq]
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith only [p.origin_norm,p.width,p.rad,he])

theorem lift_distance (hk : 1 < k) (hz : dist z (pole p.r) ≤ p.L) :
    dist (lift p.r p.b k z) (pole p.r) ≤ k*p.L+3*p.r*(k-1) := by
  have he : lift p.r p.b k z - pole p.r =
      k • (z-pole p.r) - (k-1) • (origin p.r p.b-pole p.r) := by
    rw [lift,smul_sub,smul_sub,sub_smul,sub_smul,one_smul,one_smul]; abel
  rw [dist_eq_norm,he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hk.le),
    Real.norm_of_nonneg (zero_le_one.trans hk.le),← dist_eq_norm,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left hz (zero_le_one.trans hk.le),
    mul_le_mul_of_nonneg_left p.origin_distance (sub_nonneg.mpr hk.le)]

end Track
end UniqueCFT.Entropy.Sweep.Splice.Inward
end
