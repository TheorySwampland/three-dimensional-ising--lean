module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Near the inward station a change of sign can only arise
very close to the vertical cut. The displaced point lies strictly
inside the disk, and remains above the smaller concentric circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Rise

open Set Metric Anchor

variable {p : Track} {x y k : ℝ} {z : ℂ}

theorem near_cross (h : Rise p x y k) (hf : p.r-x ≤ dist z (pole p.r))
    (ha : |z.re| ≤ 2*(k-1)*(p.b*p.r)) (hb : |z.im| ≤ 3*x) (hc : 64*z.im ≤ |z.re|) :
    lift p.r p.b k z ∈ h.finish.core := by
  let t := (k-1)*(p.b*p.r)
  let w := lift p.r p.b k z
  have ht : 0 < t := h.margin
  have hk := zero_lt_one.trans h.step
  have hw : k*x+64*t < y := by unfold t; linarith only [h.wide]
  have hy : 64*t < y := by linarith only [hw,mul_pos hk h.pos]
  have hu := mul_le_mul_of_nonneg_right h.small.le ht.le
  have hh : |z.re| ≤ 2*t := by unfold t; linarith only [ha]
  have hp : w.re = k*z.re - 2*t := by
    unfold w t
    rw [lift_re]
    ring
  have hq : w.im = k*z.im - t := by
    unfold w t
    rw [lift_im]
    ring
  have hr : |w.re| ≤ 6*t := by
    rw [hp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hk,abs_of_pos (mul_pos two_pos ht)]
    linarith only [hu,mul_le_mul_of_nonneg_left hh hk.le]
  have hi : w.im ≤ -t/2 := by
    linarith only [hq,mul_le_mul_of_nonneg_left (hc.trans hh) hk.le,hu,ht]
  have hl : -(4*y) < w.im := by
    linarith only [hq,mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hk.le,hw,ht,h.end_pos]
  have hj : 1024*y ≤ p.r := by linarith only [h.upper,p.room]
  have hd : w ∈ disk p.r := by
    change dist w (pole p.r) < p.r
    rw [← sq_lt_sq₀ dist_nonneg p.rad.le,← sub_neg,pole_dist]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at hs
    have hn : 0 < -w.im := by linarith only [hi,ht]
    have hm : 128*t < 2*p.r - 4*y := by linarith only [hy,hj,ht]
    linarith only [hs,mul_lt_mul_of_pos_right hl hn,
      mul_lt_mul_of_pos_right hm hn,mul_le_mul_of_nonneg_left hi ht.le,sq_pos_of_pos ht]
  refine ⟨Or.inl hd,?_,?_,h.floor hf⟩
  · change |w.re| < y/2
    linarith only [hr,hy,ht]
  change |w.im| < 4*y
  exact abs_lt.mpr ⟨hl,by linarith only [hi,ht,h.end_pos]⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Rise
end
