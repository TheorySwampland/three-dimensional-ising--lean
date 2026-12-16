module

public import UniqueCFT.Entropy.Pulse.Quadratic
public import UniqueCFT.Entropy.Pulse.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sharp separation of the two null boundary curves of a swept disk.
The lower comparison uses the midpoint in the tilted frame. Applying
the quadratic remainder at the two endpoints avoids differentiating
the piecewise affine bend at a junction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open PulseWord


variable {R K : ℝ} {b c : ℝ → ℝ}

/-- Cross-rail Minkowski square after subtracting the squared diameter. -/
def ridgeExcess (R : ℝ) (b c : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x - y) ^ 2 - R ^ 2 * (b x - b y) ^ 2 +
    2 * R * ((x - y) * (b x + b y) - (c x - c y))

theorem ridge_lower (hR : 0 < R) (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x - y|) (x y : ℝ) :
    (1 - R * K) * ((x - y) ^ 2 + R ^ 2 * (b x - b y) ^ 2) ≤ ridgeExcess R b c x y := by
  let m := (x + y + R * (b x - b y)) / 2
  have hx := (abs_le.mp (quadratic_error hc hb x m)).1
  have hy := (abs_le.mp (quadratic_error hc hb y m)).2
  unfold m at hx hy
  unfold ridgeExcess
  linarith only [mul_le_mul_of_nonneg_left hx hR.le, mul_le_mul_of_nonneg_left hy hR.le]

theorem ridge_upper (hR : 0 < R) (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x - y|) (x y : ℝ) :
    ridgeExcess R b c x y ≤ (1 + R * K) * (x - y) ^ 2 := by
  have hx := (abs_le.mp (quadratic_error hc hb x ((x + y) / 2))).2
  have hy := (abs_le.mp (quadratic_error hc hb y ((x + y) / 2))).1
  unfold ridgeExcess
  linarith only [mul_le_mul_of_nonneg_left hx hR.le, mul_le_mul_of_nonneg_left hy hR.le,
    sq_nonneg (R * (b x - b y))]

/-- The two profiles in their own transverse coordinates leave a
vertical margin of at least the full diameter. -/
theorem ridge_gap (hR : 0 < R) (hK : R * K ≤ 1) (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x - y|) (x y : ℝ) :
    2 * R ≤ (2 * R + c y - R * (b y) ^ 2) - (c x + R * (b x) ^ 2) +
      ((x + R * b x) - (y - R * b y)) ^ 2 / (2 * R) := by
  have he : 0 ≤ ridgeExcess R b c x y := le_trans
    (mul_nonneg (sub_nonneg.mpr hK) (by positivity)) (ridge_lower hR hc hb x y)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  unfold ridgeExcess at he
  linarith only [he]

theorem path_rail_gap {h τ k : ℝ} (hR : 0 < R) (hk : |k| * R < 1)
    (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1 / 4) (w : Path) (x y : ℝ) :
    let b := pathBend h τ k w
    let c := pathDrift h τ k w
    2 * R ≤ (2 * R + c y - R * (b y) ^ 2) - (c x + R * (b x) ^ 2) +
      ((x + R * b x) - (y - R * b y)) ^ 2 / (2 * R) :=
  ridge_gap hR ((mul_comm R _).trans_le hk.le) (hasDerivAt_pathDrift h τ k w)
    (fun x y => pathBend_sub_le k w x y hh hτ hτ') x y


end UniqueCFT.Entropy.Pulse
end
