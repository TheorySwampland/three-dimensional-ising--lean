module

public import UniqueCFT.Entropy.Inner.Polygon.Regular
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The side derivative is bounded above by the derivative in the
label parametrizing the polygon radius, with the precise speed factor.
Only the lower derivative comparison is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

/-- Change in the total length of one copy of every generating segment
per unit increase of the inradius. -/
def sideFactor (n : ℕ) := (n:ℝ) * (2 * tan (turn n / 2))

/-- The entropy after subtracting the perimeter term. -/
def polygonCost (S : Finset Site → ℝ) (n : ℕ) (q r : ℝ) :=
  average S (rounded n (side n q r) r) -
    ((n:ℝ) * side n q r + π*r) * stripCeiling S

/-- Uncorrected entropy profile along the affine label interval. -/
def labelCost (S : Finset Site → ℝ) (n : ℕ) (v r x : ℝ) :=
  average S (rounded n (side n (radius n v x r) r) r)

/-- Positive speed of a single side as the radius label varies. -/
def sideSpeed (n : ℕ) (v r : ℝ) := sideFactor n * v * r

variable {S : Finset Site → ℝ} {M x r v : ℝ} {n : ℕ}

theorem sideFactor_bounds (hn : 2 ≤ n) : 3 ≤ sideFactor n ∧ sideFactor n ≤ 8 := by
  have ht := turn_mul (by omega : 0 < n)
  obtain ⟨h₁,h₂⟩ := tan_bounds hn
  unfold sideFactor
  constructor
  · linarith only [ht,pi_gt_three,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)]
  · linarith only [ht,pi_lt_four,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)]

theorem sideSpeed_pos (hn : 2 ≤ n) (hv : 0 < v) (hr : 0 < r) : 0 < sideSpeed n v r :=
  mul_pos (mul_pos ((by norm_num : (0:ℝ) < 3).trans_le (sideFactor_bounds hn).1) hv) hr

theorem side_affine (n : ℕ) (v r x y : ℝ) :
    side n (radius n v y r) r - side n (radius n v x r) r = sideSpeed n v r * (y-x) := by
  unfold sideSpeed sideFactor side radius
  ring

theorem labelCost_ac (h : StripEntropy S M) (hn : 256 ≤ n)
    (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (labelCost S n v r) (1/16) (1/12) :=
  average_ac h.site n r (side_affine n v r) (sideSpeed_pos (by omega) hv hr).le
    (by norm_num) (show 0 < v*r/16 by positivity) (by linarith only [mul_pos hv hr])
      (fun _ hx => side_bounds hn hv hl hx hr)

theorem label_derivative_lower (h : StripEntropy S M) (hn : 256 ≤ n)
    (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hr : 0 < r)
    (hx : x ∈ Icc (1/16:ℝ) (1/12)) (hd : DifferentiableAt ℝ (labelCost S n v r) x) :
    let A := rounded n (side n (radius n v x r) r) r
    n * sideSpeed n v r * initialSlope S A ≤ deriv (labelCost S n v r) x := by
  let l := side n (radius n v x r) r
  let k := sideSpeed n v r
  have hp : 0 < l := (show 0 < v*r/16 by positivity).trans_le (side_bounds hn hv hl hx hr).1
  have hk : 0 < k := sideSpeed_pos (by omega) hv hr
  have hd' := hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.hasDerivAt.hasDerivWithinAt (s := Ici x))
  rw [Ici_sdiff_left] at hd'
  have hu : Tendsto (fun y : ℝ => k * (y-x)) (𝓝[>] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := (continuous_const.mul (continuous_id.sub continuous_const) :
        Continuous (fun y => k * (y-x))).continuousWithinAt (s := Ioi x) (x := x)
      simpa using! hh.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hk (sub_pos.mpr hy)
  let D := initialSlope S (rounded n l r)
  have hh : Tendsto (fun d : ℝ => n*k*d) (𝓝[<] D) (𝓝 (n*k*D)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd₁ : d < D)
  refine ge_of_tendsto hd' ?_
  filter_upwards [hu.eventually (side_quotient h hp n r hd₁),self_mem_nhdsWithin]
    with y hy (hy' : x < y)
  have he : l + k*(y-x) = side n (radius n v y r) r := by
    unfold l k
    rw [← side_affine,add_sub_cancel]
  rw [he, le_div_iff₀ (mul_pos hk (sub_pos.mpr hy'))] at hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy')]
  exact le_trans (le_of_eq (by ring)) hy

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
