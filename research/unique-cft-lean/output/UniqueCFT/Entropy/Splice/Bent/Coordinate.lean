module

public import UniqueCFT.Entropy.Splice.TightReading
public import UniqueCFT.Geometry.Repair.Local
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At the first splice endpoint the fractional map preserves
the two angular inequalities exactly after changing the radius
and reciprocal aperture. The positive height is reduced relative
to the quadratic gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart
open Geometry.RepairArc Geometry.RepairRadius

def bentWidth (r b : ℝ) := b*(1+2*r/3)

def bentRefuge (g : Bend) (r b : ℝ) :=
  {z ∈ wake r b | z.re < -g.d/8 ∨
    (z.re < 0 ∧ dist z (pole g.T) < g.T) ∨
    z.im < -5*r/4 ∨ 5*r < ‖z-pole r‖} ∪ sphere (pole r) r

namespace Bent

def weight (z : ℂ) := ‖divisor z‖^2

variable {g : Bend} {z : ℂ} {r b : ℝ}

theorem weight_pos (hd : divisor z ≠ 0) : 0 < weight z :=
  sq_pos_of_pos (norm_pos_iff.mpr hd)

theorem weight_formula (z : ℂ) : weight z = 1-2*z.im/3+‖z‖^2/9 := by
  simp [weight,divisor,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem width (hr : 0 < r) (b : ℝ) : bentWidth r b * small r = b*r := by
  have ht : 0 < 1+2*r/3 := by positivity
  rw [bentWidth,small,mul_assoc,mul_div_cancel₀ _ ht.ne']

theorem pos (hr : 0 < r) : 0 < small r := by unfold small; positivity

theorem small_le (hr : 0 < r) : small r ≤ r :=
  div_le_self hr.le (le_add_of_nonneg_right (by positivity))

theorem small_id (hr : 0 < r) : small r * (1 + 2*r/3) = r :=
  div_mul_cancel₀ _ (by positivity)

private def c : ℂ := ⟨0,1/3⟩

private theorem dc (z : ℂ) : ((1:ℝ):ℂ) + c*z = divisor z := by
  apply Complex.ext <;> simp [c,divisor] <;> ring

private theorem relation (hd : divisor z ≠ 0) : Relates 1 c z (bend z) := by
  rw [Relates,dc]
  exact div_mul_cancel₀ _ hd

theorem square (hd : divisor z ≠ 0) : ‖bend z‖^2 * weight z = ‖z‖^2 := by
  rw [weight,← dc z]
  exact (relation hd).norm

theorem real (hd : divisor z ≠ 0) : (bend z).re * weight z = z.re := by
  have h := (relation hd).real
  rw [dc,show c.re = 0 from rfl,zero_mul,add_zero,one_mul] at h
  exact h

theorem imag (hd : divisor z ≠ 0) :
    (bend z).im * weight z = z.im - ‖z‖^2/3 := by
  have h := (relation hd).imag
  rw [dc,show c.im = 1/3 from rfl,one_mul,one_div,inv_mul_eq_div] at h
  exact h

theorem gap_eq (r : ℝ) (z : ℂ) : gap r (z-pole r) = ‖z‖^2 := by
  rw [shifted_gap,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem height_eq (r : ℝ) (z : ℂ) :
    height r (z-pole r) = ‖z‖^2 + 2*r*z.im := by
  rw [shifted_height,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem right_height (hr : 0 < r) (hd : divisor z ≠ 0) :
    height (small r) (bend z - pole (small r)) * weight z * (1+2*r/3) =
      height r (z-pole r) := by
  rw [height_eq,height_eq,add_mul,square hd,mul_assoc (2*small r),imag hd]
  linear_combination 2 * (z.im-‖z‖^2/3) * small_id hr

theorem disk_iff (hr : 0 < r) (hd : divisor z ≠ 0) :
    bend z ∈ ball (pole (small r)) (small r) ↔ z ∈ ball (pole r) r := by
  rw [mem_ball,mem_ball,← sq_lt_sq₀ dist_nonneg (pos hr).le,
    ← sq_lt_sq₀ dist_nonneg hr.le,← sub_neg,← sub_neg (a := dist z (pole r)^2)]
  have he := right_height hr hd
  rw [height_norm,height_norm,← dist_eq_norm,← dist_eq_norm,mul_assoc] at he
  rw [← mul_lt_mul_iff_left₀ (mul_pos (weight_pos hd) (by positivity : 0 < 1+2*r/3)),
    zero_mul,he]

theorem sphere (hr : 0 < r) (hz : z ∈ Metric.sphere (pole r) r) :
    bend z ∈ Metric.sphere (pole (small r)) (small r) := by
  have hd : divisor z ≠ 0 := by
    apply divisor_ne
    have hn := (le_abs_self _).trans (Complex.abs_im_le_norm (z-pole r))
    rw [← dist_eq_norm,show dist z (pole r) = r from hz,Complex.sub_im,
      show (pole r).im = -r from rfl] at hn
    linarith only [hn]
  have he := right_height hr hd
  rw [height_norm,height_norm,← dist_eq_norm,← dist_eq_norm,show dist z (pole r) = r from hz,
    sub_self,mul_assoc] at he
  exact (sq_eq_sq₀ dist_nonneg (pos hr).le).mp (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_right
      (mul_pos (weight_pos hd) (by positivity : 0 < 1+2*r/3)).ne'))

end Bent
end UniqueCFT.Entropy.Sweep.Splice
end
