module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Contraction into all circles in the vertical frame. At the common
center the squared clearance is at least a thousand times the squared
aperture. The transverse allowance loses at most half an aperture
squared times the contraction factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve Anchor

variable (p : Track) {s D : ℝ} {z w : ℂ}

def move (s : ℝ) (z : ℂ) := s • z - (s-1) • p.hub

theorem move_re (s : ℝ) (z : ℂ) : (p.move s z).re = s*z.re := by
  rw [move,Complex.sub_re,Complex.smul_re,Complex.smul_re,
    show p.hub.re = 0 from rfl,smul_zero,sub_zero,smul_eq_mul]

theorem move_im (s : ℝ) (z : ℂ) : (p.move s z).im = s*z.im+(1-s)*(-p.ρ/2) := by
  rw [move,Complex.sub_im,Complex.smul_im,Complex.smul_im,
    show p.hub.im = -p.ρ/2 from rfl,smul_eq_mul,smul_eq_mul]
  ring

theorem move_sq (s : ℝ) (z w : ℂ) :
    dist (p.move s z) w ^ 2 = s*dist z w ^ 2 + (1-s)*dist p.hub w ^ 2 -
      s*(1-s)*dist z p.hub ^ 2 := by
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    move_re,move_im,hub]
  ring

theorem extra_move (hs : 0 < s) (ht : s < 1) (z : ℂ) :
    s*p.extra z - (1-s)*(p.ρ^2/2) ≤ p.extra (p.move s z) := by
  by_cases he : |z.re| ≤ p.ρ/2
  · rw [p.extra_zero he,mul_zero]
    exact (sub_nonpos.mpr (mul_nonneg (sub_pos.mpr ht).le
      (half_pos (sq_pos_of_pos p.size)).le)).trans (p.extra_nonneg _)
  rw [extra,extra,max_eq_right (sub_nonneg.mpr (not_le.mp he).le),p.move_re,abs_mul,
    abs_of_pos hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) p.size.le)
  exact le_of_eq (by ring)

theorem vertical_hub (j : Bool) :
    dist p.hub (Vertical.focus p j)^2 = (Vertical.radius p j+p.ρ/2)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases j <;> simp only [Vertical.focus,Vertical.radius,ite_true,ite_false,Bool.false_eq_true,
    hub,pole,Complex.neg_re,Complex.neg_im] <;> ring

theorem apron_hub : dist p.hub (-pole p.s)^2 = (p.s+p.ρ/2)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [hub,pole,Complex.neg_re,Complex.neg_im]
  ring

theorem large_s : 1023*p.ρ ≤ p.s := by linarith only [p.room,p.upper,p.size]

theorem hub_fits (hd : 1023*p.ρ ≤ D) (he : dist p.hub w ^ 2 = (D+p.ρ/2)^2) :
    p.fitsDisk D w p.hub := by
  rw [fitsDisk,he]
  linarith only [mul_le_mul_of_nonneg_right hd p.size.le,sq_pos_of_pos p.size,p.extra_nonneg p.hub]

theorem solid_hub (A : Set Bool) : p.hub ∈ p.solid A := by
  refine ⟨?_,fun i => ?_,fun j => p.hub_fits (Vertical.radius_lower p j) (p.vertical_hub j),
    fun _ => Or.inr (Or.inr (p.hub_fits p.large_s p.apron_hub))⟩
  · change |-p.ρ/2| < 4*p.ρ
    exact abs_lt.mpr ⟨by linarith only [p.size],by linarith only [p.size]⟩
  apply lt_of_lt_of_le _ (p.limWidth_bounds A i).1
  have he : orient i p.hub.re = 0 := by cases i <;> simp [orient,hub]
  exact he.trans_lt (half_pos p.size)

theorem hub_bound (hz : ‖z‖ ≤ 6*p.ρ) : dist z p.hub ≤ 7*p.ρ := by
  have hh := Complex.norm_le_abs_re_add_abs_im p.hub
  change ‖p.hub‖ ≤ |(0 : ℝ)|+|-p.ρ/2| at hh
  rw [abs_zero,abs_of_neg (by linarith only [p.size] : -p.ρ/2 < 0)] at hh
  have ht := dist_triangle z 0 p.hub
  rw [dist_zero_right,dist_zero_left] at ht
  linarith only [hz,hh,ht,p.size]

theorem move_fit (hs : 0 < s) (ht : s < 1) (hz : ‖z‖ ≤ 6*p.ρ)
    (hd : 1023*p.ρ ≤ D) (he : dist p.hub w ^ 2 = (D+p.ρ/2)^2)
    (h : D^2 ≤ dist z w ^ 2 + p.extra z) :
    p.fitsDisk D w (p.move s z) := by
  have hu : s*dist z p.hub ^ 2 ≤ (7*p.ρ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) ht.le).trans
      (pow_le_pow_left₀ dist_nonneg (p.hub_bound hz) 2)
  have hi : 0 < dist p.hub w ^ 2-D^2-s*dist z p.hub ^ 2-p.ρ^2/2 := by
    rw [he]
    linarith only [hu,mul_le_mul_of_nonneg_right hd p.size.le,sq_pos_of_pos p.size]
  rw [fitsDisk,p.move_sq]
  linarith only [p.extra_move hs ht z,mul_pos (sub_pos.mpr ht) hi,
    mul_le_mul_of_nonneg_left h hs.le]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
