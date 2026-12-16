module

public import UniqueCFT.Geometry.Polygon.Width
public import UniqueCFT.Geometry.Polygon.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polygon rounded with radius r and constructed from the prescribed
side has the exact projected width 2q in the perpendicular direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

variable {n : ℕ} {q r l y : ℝ} {z : ℂ}

theorem side_nonneg (hn : 2 ≤ n) (hq : r ≤ q) : 0 ≤ side n q r :=
  mul_nonneg (mul_nonneg zero_le_two
    ((half_pos (turn_half hn).1).le.trans (tan_bounds hn).1)) (sub_nonneg.mpr hq)

theorem height_side (hn : 2 ≤ n) (q r : ℝ) :
    (opposite n (side n q r)).im = -(2*(q-r)) := by
  rw [height_sum, side]
  have he := congrArg (fun x => -(2*(q-r)) * x) (sine_sum hn)
  linarith only [he]

theorem rounded_im_lt (hn : 0 < n) (hz : z ∈ rounded n l r) : z.im < r := by
  have h := support_rounded (show 0 ∈ Icc 0 (turn n) from ⟨le_rfl,(turn_pos hn).le⟩) hz
  simpa only [support_apply, sin_zero, cos_zero, zero_mul, one_mul, zero_add] using h

theorem rounded_height (hn : 2 ≤ n) (hz : z ∈ rounded n (side n q r) r) :
    z.im ∈ Ioo (r-2*q) r := by
  have hp : 0 < n := by omega
  have he := rounded_im_lt hp (rounded_opposite hz)
  rw [Complex.sub_im, height_side hn] at he
  exact ⟨by linarith only [he], rounded_im_lt hp hz⟩

private theorem im_ball (hz : z ∈ core n l) (h₁ : z.im-r < y) (h₂ : y < z.im+r) :
    y ∈ Complex.im '' rounded n l r := by
  let w := ((y-z.im : ℝ) : ℂ) * Complex.I
  have hn : ‖w‖ < r := by
    unfold w
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [h₁,h₂]
  exact ⟨w+z, mem_rounded.mpr ⟨z,hz,by rwa [dist_eq_norm,add_sub_cancel_right]⟩, by
    simp [w]⟩

theorem projected_width (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q) :
    Complex.im '' rounded n (side n q r) r = Ioo (r-2*q) r := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact rounded_height hn hx
  intro y hy
  have h₀ := core_zero (by omega : 0 < n) (side_nonneg hn hq)
  have h₁ := mem_core_opposite h₀
  rw [sub_zero] at h₁
  let z := opposite n (side n q r)
  have he : z.im = -(2*(q-r)) := height_side hn q r
  have hu : z.im-r < min (z.im+r) y :=
    lt_min (by linarith only [hr]) (by linarith only [hy.1,he])
  obtain ⟨a,ha,hb⟩ := exists_between hu
  obtain ⟨b,hc,hd⟩ := exists_between (max_lt (show -r < r by linarith only [hr]) hy.2)
  have hA := im_ball h₁ ha (lt_min_iff.mp hb).1
  have hB := im_ball h₀ (y := b) (by simpa using (max_lt_iff.mp hc).1) (by simpa using hd)
  have hf : Convex ℝ (Complex.im '' rounded n (side n q r) r) :=
    (convex_rounded _ _ _).linear_image Complex.imCLM.toLinearMap
  exact hf.ordConnected.out hA hB ⟨(lt_min_iff.mp hb).2.le,(max_lt_iff.mp hc).2.le⟩

end UniqueCFT.Geometry.Polygon
end
