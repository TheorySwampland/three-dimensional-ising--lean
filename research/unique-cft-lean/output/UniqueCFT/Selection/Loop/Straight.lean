module

public import UniqueCFT.Selection.Loop.Prefix
public import UniqueCFT.Entropy.Loop.Time

/-! The lattice straight-contact rate has a uniformly bounded
negative-time integral and an affine positive-time cumulative bound.
Consequently its time smoothing is integrable at every center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Filter Real Set Entropy Entropy.Sweep

variable {S : Finset Site → ℝ} {b K U : ℝ}

theorem negative_tail (h : StripEntropy S b) {u v : ℝ} (hu : u ≤ v) (hv : v ≤ 0) :
    (∫ t in u..v, straightLog S t) ≤ b := by
  have hp := (abs_nonneg _).trans (h.site 0 ∅)
  have hd : ∀ t, HasDerivAt (fun z => b * exp z ^ 2) (2 * b * exp t ^ 2) t := by
    intro t
    convert ((hasDerivAt_exp t).pow 2).const_mul b using 1
    norm_num
    ring
  have hi : IntervalIntegrable (fun z => 2 * b * exp z ^ 2) volume u v :=
    (by fun_prop : Continuous (fun z => 2 * b * exp z ^ 2)).intervalIntegrable _ _
  apply (intervalIntegral.integral_mono_on hu (h.integrable_straight _ _) hi
    (fun t _ => h.straight_le t)).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  exact (sub_le_self _ (mul_nonneg hp (sq_nonneg _))).trans
    (mul_le_of_le_one_right hp (pow_le_one₀ (exp_pos v).le (exp_le_one_iff.mpr hv)))

/-- Only an upper bound for the disk remainder is needed. -/
theorem straight_prefix (h : LogEstimate S b K U) :
    LinearIntegral (straightLog S) (b + (U - diskLog S 0) / π) K := by
  refine ⟨h.entropy.measurable_straight, h.entropy.straight_nonneg,
    h.entropy.integrable_straight, h.constant, ?_⟩
  intro u v huv
  have hm : min u 0 ≤ 0 := min_le_right _ _
  have hp : 0 ≤ max v 0 := le_max_right _ _
  have hi := h.entropy.integrable_straight (min u 0) (max v 0)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (min u 0) (max v 0))] straightLog S :=
    Eventually.of_forall fun _ => h.entropy.straight_nonneg _
  apply (intervalIntegral.integral_mono_interval (min_le_left _ _) huv
    (le_max_left _ _) hn hi).trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.entropy.integrable_straight _ 0)
    (h.entropy.integrable_straight _ _), add_assoc]
  apply add_le_add (negative_tail h.entropy hm le_rfl)
  have hc := h.cumulative hp
  rw [sub_zero] at hc
  apply le_of_mul_le_mul_left _ pi_pos
  rw [mul_add, mul_div_cancel₀ _ pi_pos.ne']
  linarith only [hc, h.disk (max v 0)]

end UniqueCFT.Selection.Loop
end
