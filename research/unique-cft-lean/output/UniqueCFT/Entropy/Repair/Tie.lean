module

public import UniqueCFT.Entropy.Repair.Motion
public import UniqueCFT.Entropy.Loop.ForceGraph

/-! Null ties on affine lines and on both sides of a circular shoulder.
A line tie for a fixed displaced site forces a circle tie with a known
radius, so no separate orientation measure computation is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Set MeasureTheory Filter

theorem ae_avoid_line (z : ℂ) (u v b : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      u * (z + rotation a (embed i)).re + v * (z + rotation a (embed i)).im ≠ b := by
  let c := z + Complex.mk u v
  have hc : z ≠ c := by
    intro he
    have hh : Complex.mk u v = 0 := (add_eq_left.mp he.symm)
    rcases h with h | h
    · exact h (congrArg Complex.re hh)
    exact h (congrArg Complex.im hh)
  rw [ae_all_iff]
  intro i
  let r := √(‖embed i‖ ^ 2 + u^2 + v^2 - 2 * (b - u*z.re - v*z.im))
  filter_upwards [ae_avoid_circle (r := r) hc] with a ha hi ht
  apply ha i hi
  have hn : ‖rotation a (embed i)‖ ^ 2 = ‖embed i‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  have he : dist (z + rotation a (embed i)) c ^ 2 =
      ‖embed i‖ ^ 2 + u^2 + v^2 - 2 * (b - u*z.re - v*z.im) := by
    rw [dist_eq_norm, show z + rotation a (embed i) - c =
      rotation a (embed i) - Complex.mk u v from add_sub_add_left_eq_sub _ _ _]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at hn ht ⊢
    linarith only [ht,hn]
  unfold r
  rw [← he, sqrt_sq dist_nonneg]

namespace Shoulder

variable {s β d : ℝ} {z : ℂ}

theorem ae_avoid_edge (hs : 0 < s) (hβ : 0 < β) (hp : β < π)
    (hd : d = 1 ∨ d = -1) (hz : z.im ≠ d*s) :
    ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
      let q := z + rotation a (embed i)
      0 < d * q.im → d * q.re ≠ abscissa s β (d*q.im) := by
  let u := tan (β / 2)
  have hu : 0 < u := tan_pos_of_pos_of_lt_pi_div_two (half_pos hβ) (by linarith)
  have hn : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hc : z ≠ Complex.mk 0 (d*s) := fun he => hz (congrArg Complex.im he)
  have hl := ae_avoid_line z (2*u*d) ((u^2-1)*d) (2*s*u^2)
    (Or.inl (mul_ne_zero (mul_pos two_pos hu).ne' hn))
  filter_upwards [hl, ae_avoid_circle (r := s) hc] with a ha hb i hi
  intro q hy he
  change d * q.re = reach s u (d * q.im) at he
  change 0 < d * q.im at hy
  unfold reach at he
  split at he
  · rename_i ht
    have hq := nonneg_of_mul_nonneg_left (hy.le.trans ht) (sq_pos_of_pos hu)
    have heq := congrArg (fun t : ℝ => t ^ 2) he
    rw [sq_sqrt (mul_nonneg hy.le hq)] at heq
    apply hb i hi
    rw [← sq_eq_sq₀ dist_nonneg hs.le, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    change (q.re - 0) * (q.re - 0) + (q.im - d*s) * (q.im - d*s) = _
    rcases hd with rfl | rfl <;> linarith only [heq]
  unfold tangent at he
  rw [eq_div_iff (mul_pos two_pos hu).ne'] at he
  apply ha i hi
  change 2*u*d*q.re + (u^2-1)*d*q.im = 2*s*u^2
  linarith only [he]

end Shoulder
end UniqueCFT.Entropy.Sweep
end
