module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Depth into one of the two opposed caps, measured from its pole.
The original two radii need not agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

def rise (p : Track) (j : Bool) (z : ℂ) := if j then -p.ρ-z.im else z.im

def radius (p : Track) (j : Bool) := if j then p.r-p.ρ else p.capRadius

def focus (p : Track) (j : Bool) := if j then pole p.r else -pole p.capRadius

variable {p : Track} {B U V : Set ℂ} {q : ℝ} {i j : Bool} {z w : ℂ}

theorem radius_lower (p : Track) (j : Bool) : 1023*p.ρ ≤ radius p j := by
  cases j
  · exact (by linarith only [p.size,p.cap_large] : 1023*p.ρ ≤ p.capRadius)
  exact (by linarith only [p.room] : 1023*p.ρ ≤ p.r-p.ρ)

theorem radius_pos (p : Track) (j : Bool) : 0 < radius p j :=
  (mul_pos (by norm_num) p.size).trans_le (radius_lower p j)

theorem radius_upper (p : Track) (j : Bool) : radius p j ≤ p.s := by
  apply le_trans _ p.upper
  cases j
  · change p.r/(curvature-1) ≤ p.r
    exact div_le_self p.rad.le (by unfold curvature; norm_num)
  exact sub_le_self _ p.size.le

theorem focus_sq (p : Track) (j : Bool) (z : ℂ) :
    dist z (focus p j)^2 - radius p j^2 =
      z.re^2 + rise p j z^2 - 2*radius p j*rise p j z := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases j <;> simp only [focus,pole,radius,rise,Bool.false_eq_true,ite_true,ite_false,
    Complex.neg_re,Complex.neg_im] <;> ring

theorem center_sq (p : Track) (q : ℝ) (j : Bool) (z : ℂ) :
    dist z (center p q j)^2 = z.re^2 + (rise p j z-q)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases j <;> simp only [center,rise,Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem go_im (p : Track) (q : ℝ) (j : Bool) (z : ℂ) :
    |(go p q j z).im| = |rise p j z-q| := by
  rw [go_eq,Complex.sub_im]
  cases j
  · exact abs_sub_comm q z.im
  change |-p.ρ-q-z.im| = |-p.ρ-z.im-q|
  rw [sub_right_comm]

theorem rise_lip (p : Track) (j : Bool) (z w : ℂ) :
    |rise p j z-rise p j w| ≤ dist z w := by
  have hi := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im,← dist_eq_norm] at hi
  cases j
  · exact hi
  change |-p.ρ-z.im-(-p.ρ-w.im)| ≤ dist z w
  rwa [sub_sub_sub_cancel_left,abs_sub_comm]

theorem re_lip (z w : ℂ) : |z.re-w.re| ≤ dist z w := by
  rw [← Complex.sub_re,dist_eq_norm]
  exact Complex.abs_re_le_norm _

theorem pad_strip (hz : z ∈ pad p q j) :
    |z.re| < q ∧ rise p j z ∈ Ioo 0 (2*q) := by
  have hx := (re_lip z (center p q j)).trans_lt (mem_ball.mp hz)
  have hy := (rise_lip p j z (center p q j)).trans_lt (mem_ball.mp hz)
  rw [center_re,sub_zero] at hx
  rw [show rise p j (center p q j) = q by
    cases j <;> simp [rise,center]] at hy
  exact ⟨hx,by constructor <;> linarith only [(abs_lt.mp hy).1,(abs_lt.mp hy).2]⟩

theorem pad_cap (hs : q ≤ p.ρ/1024) (hz : z ∈ pad p q j) :
    dist z (focus p j) < radius p j := by
  have ht := mem_ball.mp hz
  have hu := (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans ht.le)).mpr ht
  rw [center_sq] at hu
  have hv : q ≤ radius p j := by linarith only [hs,p.size,radius_lower p j]
  rw [← sq_lt_sq₀ dist_nonneg (radius_pos p j).le,← sub_neg,focus_sq]
  linarith only [hu,mul_le_mul_of_nonneg_right hv (pad_strip hz).2.1.le]

theorem closure_focus (h : Vertical p B U V) (hz : z ∈ closure (U ∪ B ∪ V))
    (hx : |z.re| ≤ p.ρ/4) (j : Bool) :
    radius p j ≤ dist z (focus p j) := by
  have hh := ((h.locality z hx).mp hz).2
  cases j
  · exact hh.1
  exact hh.2

theorem pad_free (h : Vertical p B U V) (hs : q ≤ p.ρ/1024) (hz : z ∈ pad p q j) :
    z ∉ closure (U ∪ B ∪ V) := by
  intro he
  exact (pad_cap hs hz).not_ge (h.closure_focus he
    (by linarith only [(pad_strip hz).1,hs,p.size]) j)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
