module

public import UniqueCFT.Entropy.Inner.Polygon.Side
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute continuity of the regular polygon entropy in a positive
side interval. A dilation encloses each larger polygon, so a single
area bound works on the entire interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon
open scoped Pointwise Interval

variable {S : Finset Site → ℝ} {M a b x y κ : ℝ} {n : ℕ}

theorem rounded_mono (hxy : x ≤ y) (n : ℕ) (r : ℝ) :
    rounded n x r ⊆ rounded n y r := by
  rw [← body_const, ← body_const]
  exact body_mono (fun _ => hxy) r

theorem factor_bound (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (y/x)^2 - 1 ≤ (y-x) * (2*b/a^2) := by
  have hp := ha.trans_le hx
  have hm : (y+x)/x^2 ≤ 2*b/a^2 :=
    (div_le_div_of_nonneg_right (by linarith only [hxy,hy] : y+x ≤ 2*b) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith only [ha,hx,hxy,hy]) (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hx 2))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hxy))
  field_simp
  ring

theorem average_dist (hb : SiteBound S M) (n : ℕ) (r : ℝ)
    (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    dist (average S (rounded n x r)) (average S (rounded n y r)) ≤
      (2*b/a^2 * volume.real (rounded n b r) * M) * (y-x) := by
  have hp := ha.trans_le hx
  have hs : rounded n y r ⊆ (y/x) • rounded n x r := by
    simpa only [div_mul_cancel₀ y hp.ne'] using rounded_dilate ((one_le_div hp).mpr hxy) n r x
  have hm := average_dilate_bound hb (div_pos (hp.trans_le hxy) hp).le
    (window_rounded _ _ _) (window_rounded _ _ _) (rounded_mono hxy n r) hs
  have hM := (abs_nonneg _).trans (hb 0 ∅)
  have hv := measureReal_mono (μ := volume) (rounded_mono (hxy.trans hy) n r)
    (window_rounded _ _ _).bounded.measure_lt_top.ne
  have he := factor_bound ha hx hxy hy
  have hu := mul_le_mul he hv measureReal_nonneg
    (mul_nonneg (sub_nonneg.mpr hxy)
      (div_nonneg (mul_nonneg zero_le_two (hp.le.trans (hxy.trans hy))) (sq_nonneg _)))
  rw [dist_comm, Real.dist_eq]
  exact hm.trans ((by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu hM).trans_eq ?_)
    · ring
    · ring))

/-- Uniform side comparison pulled back along an affine family. -/
theorem average_ac (hb : SiteBound S M) (n : ℕ) (r : ℝ)
    {f : ℝ → ℝ} (hf : ∀ x y, f y - f x = κ * (y-x)) (hk : 0 ≤ κ)
    {u v : ℝ} (huv : u ≤ v) (ha : 0 < a) (hav : a ≤ b)
    (hm : ∀ x ∈ Icc u v, f x ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (fun x => average S (rounded n (f x) r)) u v := by
  have hp : 0 < b := ha.trans_le hav
  have hM := (abs_nonneg _).trans (hb 0 ∅)
  have he : 0 ≤ 2*b/a^2 * volume.real (rounded n b r) * M * κ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) hM) hk
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨_,he⟩)
  rw [uIcc_of_le huv]
  apply LipschitzOnWith.of_dist_le_mul
  have h (x : ℝ) (hx : x ∈ Icc u v) (y : ℝ) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
      dist (average S (rounded n (f x) r)) (average S (rounded n (f y) r)) ≤
        2*b/a^2 * volume.real (rounded n b r) * M * κ * dist x y := by
    have ht : f x ≤ f y := sub_nonneg.mp
      ((mul_nonneg hk (sub_nonneg.mpr hxy)).trans_eq (hf x y).symm)
    rw [dist_comm x y, Real.dist_eq y x, abs_of_nonneg (sub_nonneg.mpr hxy),
      mul_assoc _ κ, ← hf]
    exact average_dist hb n r ha (hm x hx).1 ht (hm y hy).2
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact h x hx y hy hxy
  · rw [dist_comm,dist_comm x y]
    exact h y hy x hx hxy

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
