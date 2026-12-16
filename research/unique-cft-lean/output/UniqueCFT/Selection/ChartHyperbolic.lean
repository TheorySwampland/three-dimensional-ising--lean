module

public import UniqueCFT.Selection.ChartPower
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-! Local energy estimates for a center, stable and unstable splitting.
Only scalar norm bounds are needed. An unstable direction is treated
by the same contraction estimate as a stable one, in reverse time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

/-- Norms of the center residual, stable component and unstable component,
together with the signed potential on the center. -/
structure SplitState where
  drift : ℝ
  stable : ℝ
  unstable : ℝ
  potential : ℝ
  drift_nonneg : 0 ≤ drift
  stable_nonneg : 0 ≤ stable
  unstable_nonneg : 0 ≤ unstable

namespace SplitState

/-- Scale of one block step. -/
def size (x : SplitState) : ℝ := x.drift + x.stable + x.unstable

/-- The stable term enters with a minus sign to give an increasing energy. -/
def energy (x : SplitState) : ℝ := x.potential + x.unstable ^ 2 - x.stable ^ 2

theorem size_nonneg (x : SplitState) : 0 ≤ x.size :=
  add_nonneg (add_nonneg x.drift_nonneg x.stable_nonneg) x.unstable_nonneg

theorem stable_le (x : SplitState) : x.stable ≤ x.size := by
  unfold size
  linarith only [x.drift_nonneg, x.unstable_nonneg]

theorem unstable_le (x : SplitState) : x.unstable ≤ x.size :=
  le_add_of_nonneg_left (add_nonneg x.drift_nonneg x.stable_nonneg)

theorem size_sq_le (x : SplitState) :
    x.size ^ 2 ≤ 3 * (x.drift ^ 2 + x.stable ^ 2 + x.unstable ^ 2) := by
  unfold size
  linarith only [sq_nonneg (x.drift - x.stable), sq_nonneg (x.drift - x.unstable),
    sq_nonneg (x.stable - x.unstable)]

end SplitState

/-- One gap bounds both center gain from below and contraction away from one.
The factor B bounds relative growth of the size, the observed speed, and
the power of the center potential. The error is dimensionless. -/
structure SplitControl where
  p : ℝ
  gap : ℝ
  B : ℝ
  error : ℝ
  half : 1 / 2 ≤ p
  lt_one : p < 1
  pos : 0 < gap
  le_one : gap ≤ 1
  growth : 1 ≤ B
  error_nonneg : 0 ≤ error
  small : (1 + 6 * B) * error ≤ gap / 6

namespace SplitControl

variable (d : SplitControl)

theorem p_nonneg : 0 ≤ d.p := by linarith only [d.half]
theorem B_nonneg : 0 ≤ d.B := zero_le_one.trans d.growth

/-- Constants used by the signed-power length theorem. -/
def power : PowerControl where
  p := d.p
  a := d.gap / 6
  b := (d.B + 1) * d.B
  c := d.B
  nonneg := d.p_nonneg
  lt_one := d.lt_one
  gain := div_pos d.pos (by norm_num)
  slope := mul_nonneg (add_nonneg d.B_nonneg zero_le_one) d.B_nonneg
  speed := d.B_nonneg

/-- Input needed at the two ends of a step in local coordinates. -/
structure Local (x : SplitState) : Prop where
  stable : x.stable ≤ 1
  unstable : x.unstable ≤ 1
  potential : |x.potential| ^ d.p ≤ d.B * x.size

/-- Perturbed hyperbolic estimates and a lower bound on the center gain. -/
structure Advance (x y : SplitState) : Prop where
  start : d.Local x
  finish : d.Local y
  stable : y.stable ≤ (1 - d.gap) * x.stable + d.error * x.size
  unstable : x.unstable ≤ (1 - d.gap) * y.unstable + d.error * x.size
  center : d.gap * x.drift ^ 2 - d.error * x.size ^ 2 ≤ y.potential - x.potential
  growth : y.size ≤ d.B * x.size

private theorem square_power {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : (x ^ 2) ^ d.p ≤ x := by
  rw [← Real.rpow_natCast_mul hx 2]
  exact Real.rpow_le_self_of_le_one hx h1 (by norm_num; linarith only [d.half])

/-- The center slope bound extends to the signed energy for p ≥ 1/2. -/
theorem slope_bound {x : SplitState} (hx : d.Local x) :
    |x.energy| ^ d.p ≤ (d.B + 1) * x.size := by
  have he : |x.energy| ≤ |x.potential| + x.unstable ^ 2 + x.stable ^ 2 := by
    apply (abs_sub _ _).trans
    have h := abs_add_le x.potential (x.unstable ^ 2)
    rw [abs_of_nonneg (sq_nonneg x.unstable)] at h
    rwa [abs_of_nonneg (sq_nonneg x.stable), add_le_add_iff_right]
  apply (Real.rpow_le_rpow (abs_nonneg _) he d.p_nonneg).trans
  apply (Real.rpow_add_le_add_rpow (add_nonneg (abs_nonneg _) (sq_nonneg _))
    (sq_nonneg _) d.p_nonneg d.lt_one.le).trans
  have hsum := Real.rpow_add_le_add_rpow (abs_nonneg x.potential) (sq_nonneg x.unstable)
    d.p_nonneg d.lt_one.le
  have hu := d.square_power x.unstable_nonneg hx.unstable
  have hs := d.square_power x.stable_nonneg hx.stable
  have hy : x.stable + x.unstable ≤ x.size := by
    unfold SplitState.size
    linarith only [x.drift_nonneg]
  linarith only [hsum, hx.potential, hu, hs, hy]

/-- Squaring a perturbed contraction without differentiating either norm. -/
private theorem contraction {s t v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hs' : s ≤ d.B * v) (ht' : t ≤ d.B * v)
    (h : t ≤ (1 - d.gap) * s + d.error * v) :
    d.gap * s ^ 2 - 2 * d.B * d.error * v ^ 2 ≤ s ^ 2 - t ^ 2 := by
  have hg0 := sub_nonneg.mpr d.le_one
  have hg1 : 1 - d.gap ≤ 1 := sub_le_self _ d.pos.le
  have hsum := add_nonneg ht (mul_nonneg hg0 hs)
  have hsum' : t + (1 - d.gap) * s ≤ 2 * d.B * v := by
    linarith only [ht', hs', mul_le_of_le_one_left hs hg1]
  have hprod := (mul_le_mul_of_nonneg_right
    (show t - (1 - d.gap) * s ≤ d.error * v by linarith only [h]) hsum).trans
      (mul_le_mul_of_nonneg_left hsum' (mul_nonneg d.error_nonneg hv))
  have hsq := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hg0 hg1) (sq_nonneg s)
  linarith only [hprod, hsq]

theorem gain_bound {x y : SplitState} (h : d.Advance x y) :
    d.gap / 6 * x.size ^ 2 ≤ y.energy - x.energy := by
  have hv := le_mul_of_one_le_left x.size_nonneg d.growth
  have hs := d.contraction x.stable_nonneg y.stable_nonneg x.size_nonneg
    (x.stable_le.trans hv) (y.stable_le.trans h.growth) h.stable
  have hu := d.contraction y.unstable_nonneg x.unstable_nonneg x.size_nonneg
    (y.unstable_le.trans h.growth) (x.unstable_le.trans hv) h.unstable
  have herror : 0 ≤ 2 * d.B * d.error * x.size ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) d.B_nonneg) d.error_nonneg) (sq_nonneg _)
  have hdrop : x.unstable ^ 2 - y.unstable ^ 2 ≤ 2 * d.B * d.error * x.size ^ 2 :=
    by linarith only [hu, mul_nonneg d.pos.le (sq_nonneg y.unstable)]
  have hrev := (mul_le_mul_of_nonneg_left hdrop d.pos.le).trans
    (mul_le_of_le_one_left herror d.le_one)
  have hsize := mul_le_mul_of_nonneg_left x.size_sq_le d.pos.le
  have hsmall := mul_le_mul_of_nonneg_right d.small (sq_nonneg x.size)
  unfold SplitState.energy
  linarith only [hsize, hsmall, h.center, hs, hu, hrev]

/-- The scalar one-step input for the signed-power theorem. -/
theorem step {x y : SplitState} (h : d.Advance x y) :
    d.power.Step x.energy y.energy x.size := by
  refine ⟨x.size_nonneg, d.gain_bound h, (d.slope_bound h.start).trans ?_,
    (d.slope_bound h.finish).trans ?_⟩
  · change (d.B + 1) * x.size ≤ (d.B + 1) * d.B * x.size
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left x.size_nonneg d.growth)
      (add_nonneg d.B_nonneg zero_le_one)
  · change (d.B + 1) * y.size ≤ (d.B + 1) * d.B * x.size
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.growth (add_nonneg d.B_nonneg zero_le_one)

end SplitControl
end UniqueCFT.Selection
end
