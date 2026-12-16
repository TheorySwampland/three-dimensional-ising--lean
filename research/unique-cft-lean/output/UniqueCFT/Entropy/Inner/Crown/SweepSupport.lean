module

public import UniqueCFT.Entropy.Inner.Crown.SweepFrame
public import UniqueCFT.Geometry.Crown.SweepScale
import Mathlib.Tactic.Linarith

/-! The supporting inequalities on both first arcs. In the reflected
direction only the first generator can increase the height, and its
full contribution is exactly the horizontal translation between the
two endpoints of the top edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r l θ : ℝ} {g : Layout} {z : ℂ}

private theorem left_support (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n))
    (hz : z ∈ core n l) : support (-θ) z ≤ l * sin θ := by
  obtain ⟨x,hx,rfl⟩ := hz
  let k : Fin n := ⟨0,by omega⟩
  rw [centerMap_apply,map_sum]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1
    (hθ.2.trans ((turn_half hn).2.trans (half_le_self pi_pos.le)))
  calc
    _ ≤ ∑ j : Fin n, if j = k then l*sin θ else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [map_smul,smul_eq_mul,support_edge]
      split
      next h =>
        subst j
        simp only [k,Nat.cast_zero,zero_mul,add_zero,sin_neg,mul_neg]
        have hu : -l ≤ x k := hx.1 k
        linarith only [mul_le_mul_of_nonneg_right hu hs]
      next h =>
        have hj : (1:ℝ) ≤ j.val := by
          have hj' : j.val ≠ 0 := fun hj => h (Fin.ext hj)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj'
        have ht : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
        have hp := (turn_half hn).1
        have ha := mul_le_mul_of_nonneg_right hj hp.le
        have hb := mul_le_mul_of_nonneg_right ht hp.le
        rw [turn_mul (by omega : 0 < n)] at hb
        exact mul_nonpos_of_nonpos_of_nonneg (hx.2 j) (sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [ha,hθ.2]) (by linarith only [hb,hθ.1]))
    _ = _ := by simp

private theorem left_rounded (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n))
    (hz : z ∈ rounded n l r) : support (-θ) z < r + l*sin θ := by
  obtain ⟨w,hw,hd⟩ := mem_rounded.mp hz
  rw [dist_eq_norm] at hd
  have hs := (support_le (-θ) (z-w)).trans_lt hd
  rw [map_sub] at hs
  linarith only [hs,left_support hn hθ hw]

theorem Track.support (h : g.Track n N b e) (_hr : r ∈ Icc b e) (hz : z ∈ g.body n r)
    (j : Bool) (hθ : θ ∈ Icc 0 (turn n)) :
    sin θ * (axis j z.re - (g.X-r*g.s)) + cos θ * (z.im + r*g.c) < r := by
  change z - g.anchor r ∈ rounded n (g.span r) r at hz
  have hn := h.large
  cases j
  · have ht := left_rounded (by omega : 2 ≤ n) hθ hz
    simp only [support_apply,sin_neg,cos_neg,Complex.sub_re,Complex.sub_im,anchor,span] at ht
    simp only [axis,Bool.false_eq_true,↓reduceIte]
    linarith only [ht]
  · have ht := support_rounded hθ hz
    simpa only [support_apply,Complex.sub_re,Complex.sub_im,anchor,sub_neg_eq_add,axis,
      ↓reduceIte] using ht

end UniqueCFT.Geometry.Crown.Layout
end
