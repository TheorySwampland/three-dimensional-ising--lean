module

public import UniqueCFT.Geometry.Polygon.Support
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Convexity, central symmetry and exact projected width of the
sum of equal generating segments. The sine sum telescopes on the
angles halfway between successive sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

open scoped Pointwise

variable {n : ℕ} {l r θ : ℝ} {z : ℂ}

theorem rounded_eq_add (n : ℕ) (l r : ℝ) :
    rounded n l r = core n l + ball (0 : ℂ) r := by
  ext z
  rw [mem_rounded, Set.mem_add]
  constructor
  · rintro ⟨c,hc,hz⟩
    refine ⟨c,hc,z-c,?_,add_sub_cancel _ _⟩
    rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
  · rintro ⟨c,hc,w,hw,rfl⟩
    exact ⟨c,hc,by simpa using hw⟩

theorem convex_rounded (n : ℕ) (l r : ℝ) : Convex ℝ (rounded n l r) := by
  rw [rounded_eq_add]
  exact (convex_core _ _).add (convex_ball _ _)

/-- Opposite vertex of the closed polygon, relative to the origin. -/
def opposite (n : ℕ) (l : ℝ) := centerMap n (fun _ => -l)

theorem mem_core_opposite (hz : z ∈ core n l) : opposite n l - z ∈ core n l := by
  obtain ⟨t,ht,rfl⟩ := hz
  unfold opposite
  rw [← map_sub]
  refine ⟨_,⟨?_,?_⟩,rfl⟩
  · intro j
    change -l ≤ -l - t j
    linarith only [show t j ≤ 0 from ht.2 j]
  · intro j
    exact sub_nonpos.mpr (ht.1 j)

theorem rounded_opposite (hz : z ∈ rounded n l r) : opposite n l - z ∈ rounded n l r := by
  obtain ⟨c,hc,hz⟩ := mem_rounded.mp hz
  refine mem_rounded.mpr ⟨_,mem_core_opposite hc, ?_⟩
  rw [dist_eq_norm, show opposite n l - z - (opposite n l - c) = c-z by abel,
    norm_sub_rev, ← dist_eq_norm]
  exact hz

theorem height_sum (n : ℕ) (l : ℝ) :
    (opposite n l).im = -l * ∑ j : Fin n, sin ((j:ℝ) * turn n) := by
  simp only [opposite, centerMap_apply, Complex.im_sum, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    edgeVector_im, Finset.mul_sum]

theorem sine_sum (hn : 2 ≤ n) :
    tan (turn n / 2) * (∑ j : Fin n, sin ((j:ℝ) * turn n)) = 1 := by
  have hp : 0 < n := by omega
  let β := turn n
  let f := fun k : ℕ => cos ((k:ℝ)*β - β/2)
  have he (k : ℕ) : f k - f (k+1) = 2 * sin (β/2) * sin ((k:ℝ)*β) := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, show ((k:ℝ)+1)*β - β/2 = k*β + β/2 by ring,
      cos_sub, cos_add]
    ring
  have ht : (2 * sin (β/2)) * (∑ j : Fin n, sin ((j:ℝ)*β)) = 2*cos (β/2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => sin ((k:ℝ) * β)), Finset.mul_sum]
    simp_rw [← he]
    rw [Finset.sum_range_sub']
    unfold f β
    rw [Nat.cast_zero, zero_mul, zero_sub, cos_neg, turn_mul hp, cos_pi_sub]
    ring
  have hu : β ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast hn)
  have hc : 0 < cos (β/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [show 0 < β from turn_pos hp,pi_pos],by linarith only [hu,pi_pos]⟩
  change tan (β/2) * (∑ j : Fin n, sin ((j:ℝ)*β)) = 1
  rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_eq_iff hc.ne']
  linarith only [ht]

end UniqueCFT.Geometry.Polygon
end
