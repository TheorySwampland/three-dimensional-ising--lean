module

public import UniqueCFT.Entropy.Splice.Inward.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two windows containing the entire backward wing are disks
with a small excluded set. Its upper circle meets the narrow gap
between the two transverse circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Set Real Metric Anchor

def cavity (r b s d : ℝ) (i : Bool) := {z : ℂ |
  (curvature-1)*‖z‖^2 ≤ 2*r*z.im ∨
  (0 ≤ ‖z‖^2 + 2*r*z.im ∧ ‖z‖^2 ≤ 4*(b*r)*z.re ∧
    (d^2 ≤ ‖z‖^2 ∨ ‖z‖^2 ≤ 2*s*z.im) ∧ (i = true → (b*r)*z.re ≤ ‖z‖^2))}

def innerCavity (r b s d : ℝ) (i : Bool) := {z : ℂ |
  (curvature-1)*‖z‖^2 < 2*r*z.im ∨
  (0 < ‖z‖^2 + 2*r*z.im ∧ ‖z‖^2 < 4*(b*r)*z.re ∧
    (d^2 < ‖z‖^2 ∨ ‖z‖^2 < 2*s*z.im) ∧ (i = true → (b*r)*z.re < ‖z‖^2))}

theorem closed_cavity (r b s d : ℝ) (i : Bool) : IsClosed (cavity r b s d i) := by
  unfold cavity
  have hh : IsClosed {z : ℂ | i = true → (b*r)*z.re ≤ ‖z‖^2} := by
    cases i
    · simp
    simp only [forall_const]
    exact isClosed_le (by fun_prop) (by fun_prop)
  have ht : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  have hy := Complex.continuous_im
  have hx := Complex.continuous_re
  exact (isClosed_le (ht.const_mul (curvature-1)) (hy.const_mul (2*r))).union
    ((isClosed_le (continuous_const (y := (0:ℝ))) (ht.add (hy.const_mul (2*r)))).inter
      ((isClosed_le ht (hx.const_mul (4*(b*r)))).inter
        (((isClosed_le (continuous_const (y := d^2)) ht).union (isClosed_le ht (hy.const_mul (2*s)))).inter hh)))

theorem open_innerCavity (r b s d : ℝ) (i : Bool) : IsOpen (innerCavity r b s d i) := by
  unfold innerCavity
  have hh : IsOpen {z : ℂ | i = true → (b*r)*z.re < ‖z‖^2} := by
    cases i
    · simp
    simp only [forall_const]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have ht : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
  have hy := Complex.continuous_im
  have hx := Complex.continuous_re
  exact (isOpen_lt (ht.const_mul (curvature-1)) (hy.const_mul (2*r))).union
    ((isOpen_lt (continuous_const (y := (0:ℝ))) (ht.add (hy.const_mul (2*r)))).inter
      ((isOpen_lt ht (hx.const_mul (4*(b*r)))).inter
        (((isOpen_lt (continuous_const (y := d^2)) ht).union (isOpen_lt ht (hy.const_mul (2*s)))).inter hh)))

theorem cavity_inside (r b s d : ℝ) (i : Bool) :
    innerCavity r b s d i ⊆ cavity r b s d i := by
  rintro z (hz|⟨h₁,h₂,h₃,h₄⟩)
  · exact .inl hz.le
  exact .inr ⟨h₁.le,h₂.le,h₃.imp le_of_lt le_of_lt,fun h => (h₄ h).le⟩

namespace Track
variable (p : Track) {z : ℂ}

theorem tight_width : 1024*curvature*(p.b*p.r) ≤ p.r := by
  linarith only [mul_le_mul_of_nonneg_right p.narrow p.rad.le]

theorem slope_bound (hd : 0 ≤ ‖z‖^2+2*p.r*z.im)
    (hb : ‖z‖^2 ≤ 4*(p.b*p.r)*z.re)
    (hu : 2*p.r*z.im < (curvature-1)*‖z‖^2) :
    0 < z.re ∧ 64*|z.im| ≤ z.re ∧ ‖z‖ ≤ 4*(p.b*p.r) := by
  have hp : 0 < 4*(p.b*p.r) := mul_pos (by norm_num) p.length
  have hx : 0 < z.re := by
    by_contra! hn
    have hh : ‖z‖^2 = 0 := le_antisymm (hb.trans (mul_nonpos_of_nonneg_of_nonpos hp.le hn))
      (sq_nonneg _)
    rw [hh] at hu hd
    linarith only [hu,hd]
  have hk : 1 ≤ curvature := by norm_num [curvature]
  have hy : 2*p.r*|z.im| ≤ curvature*‖z‖^2 := by
    rcases le_total 0 z.im with hi|hi
    · rw [abs_of_nonneg hi]
      linarith only [hu,sq_nonneg ‖z‖]
    rw [abs_of_nonpos hi]
    linarith only [hd,le_mul_of_one_le_left (sq_nonneg ‖z‖) hk]
  refine ⟨hx,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p.rad
    linarith only [hy,mul_le_mul_of_nonneg_left hb curvature_pos.le,
      mul_le_mul_of_nonneg_right p.tight_width hx.le,mul_pos p.rad hx]
  apply le_of_mul_le_mul_right _ (hx.trans_le (Complex.re_le_norm z))
  linarith only [hb,mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hp.le]

theorem slot (_hx : 0 < z.re) (hy : 64*|z.im| ≤ z.re) :
    ‖z‖^2 ≤ 5/4*z.re^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (abs_nonneg _)) hy 2
  rw [mul_pow,sq_abs] at hh
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith only [hh,sq_nonneg z.re,sq_nonneg z.im]

end Track
end UniqueCFT.Entropy.Sweep.Splice.Inward
end
