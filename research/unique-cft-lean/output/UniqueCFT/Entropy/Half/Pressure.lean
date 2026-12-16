module

public import UniqueCFT.Entropy.Half.Line
public import UniqueCFT.Entropy.Half.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Angular averages of the forward and reverse histories at a probe
site. The reverse reading is nonnegative by pairing opposite frames.
No boundary value of a limiting pressure is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Set Sweep MeasureTheory Filter Metric

variable {L : ℝ} {z : ℂ} {S : Finset Site → ℝ} {M : ℝ}

theorem probe_pos (hz : z ∈ probe L) : 0 < ‖z‖ := by
  have hx := (probe_sector L hz).1.1
  exact hx.trans_le (Complex.re_le_norm _)

private theorem rotate (a b : Circle) (w : ℂ) :
    rotation (b * a) w = rotation b (rotation a w) := by
  simp only [rotation_apply, Circle.coe_mul, mul_assoc]

theorem past_pressure (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    (hz : z ∈ probe L) :
    Repair.pressure S (past L z) z = TwoSided.pressure S (Step.halfDisk (20 * L)) 0 := by
  rw [TwoSided.finite_pressure hs hb he (Step.window_halfDisk _), Repair.pressure,
    Repair.pressure]
  conv_lhs => rw [← integral_mul_left_eq_self _ (direction z)]
  apply integral_congr_ae
  filter_upwards [TwoSided.ae_horizontal] with a ha
  apply congrArg (increment S 0)
  ext i
  rw [Repair.mem_env (window_past _ _), Repair.mem_env (Step.window_halfDisk _)]
  apply and_congr_right
  intro hi
  have ht := ha i hi
  simp only [past, Step.halfDisk, TwoSided.flat, mem_inter_iff, mem_ofPred_eq,
    rotate a (direction z), mem_ball, dist_eq_norm, add_sub_cancel_left,
    LinearIsometryEquiv.norm_map, side_rotate, zero_add, sub_zero]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h =>
    mul_nonpos_of_nonneg_of_nonpos (probe_pos hz).le h.le⟩
  by_contra! hh
  exact (mul_pos (probe_pos hz) (lt_of_le_of_ne hh ht.symm)).not_ge h

private theorem opposite (hz : z ∈ probe L) {a : Circle}
    (ha : ∀ i : Site, i ≠ 0 → (rotation a (embed i)).im ≠ 0) :
    Disjoint (Repair.environment (future L z) (direction z * a) z)
      (Repair.environment (future L z) (direction z * (-1 * a)) z) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi,h₁⟩ := (Repair.mem_env (window_future _ _) _ _ _).mp hi
  have h₂ := ((Repair.mem_env (window_future _ _) _ _ _).mp hj).2
  have hm : rotation (-1 * a) (embed i) = -rotation a (embed i) := by simp [rotation_apply]
  rw [rotate] at h₁
  rw [rotate, hm, map_neg] at h₂
  have hplus (w : ℂ) : z + z - (z + w) = z + -w := by abel
  have hminus (w : ℂ) : z + z - (z + -w) = z + w := by abel
  have hu := future_side hz h₁ (by rw [hplus]; exact h₂.1)
  have hv := future_side hz h₂ (by rw [hminus]; exact h₁.1)
  rw [side_rotate] at hu
  rw [← map_neg, side_rotate, Complex.neg_im, mul_neg] at hv
  exact (mul_ne_zero (probe_pos hz).ne' (ha i hi)) (by linarith)

private theorem integrable_turned (hb : SiteBound S M) (L : ℝ) (z : ℂ) (b : Circle) :
    Integrable (fun a => Repair.score S (future L z) (b * a) z) orientation := by
  have hm := (Repair.measurable_score S (window_future L z)).comp
    (show Measurable (fun a : Circle => (b * a,z)) by fun_prop)
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.score_bound hb _ _ _)

theorem future_nonneg (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    (hz : z ∈ probe L) : 0 ≤ Repair.pressure S (future L z) z := by
  let f := fun a => Repair.score S (future L z) a z
  let b := direction z
  have hh : 0 ≤ ∫ a, f (b * a) + f ((b * -1) * a) ∂orientation := by
    apply integral_nonneg_of_ae
    filter_upwards [TwoSided.ae_horizontal] with a ha
    rw [mul_assoc b (-1) a]
    exact weak_zero hs hb he (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
      (opposite hz ha)
  rw [integral_add (integrable_turned hb L z b) (integrable_turned hb L z (b * -1)),
    integral_mul_left_eq_self f, integral_mul_left_eq_self f] at hh
  change 0 ≤ ∫ a, f a ∂orientation
  linarith only [hh]

end UniqueCFT.Entropy.Half
end
