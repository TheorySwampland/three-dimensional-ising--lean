module

public import UniqueCFT.Geometry.Cone.Average

/-! Reversal of any full-turn average, with the position of the
angular origin left free. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open Geometry.Cone MeasureTheory
open scoped Real

variable {f : ℝ → ℝ}

theorem turn_mean_reverse (hp : Function.Periodic f (2*π)) (hi : Integrable f turn)
    (c : ℝ) : Integrable (fun θ => f (c-θ)) turn ∧ mean (fun θ => f (c-θ)) = mean f := by
  have h₀ : IntervalIntegrable f volume 0 (2*π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le turn_pos.le).mpr hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le turn_pos.le).mp
    simpa only [sub_self,sub_sub_cancel] using
      (hp.intervalIntegrable₀ turn_pos.ne' h₀ c (c-2*π)).comp_sub_left c
  · unfold mean turn
    rw [← intervalIntegral.integral_of_le turn_pos.le,
      ← intervalIntegral.integral_of_le turn_pos.le,intervalIntegral.integral_comp_sub_left]
    exact congrArg (· / (2*π)) (by
      simpa only [sub_zero,sub_add_cancel,zero_add] using hp.intervalIntegral_add_eq (c-2*π) 0)

theorem turn_mean_neg (hp : Function.Periodic f (2*π)) (hi : Integrable f turn) :
    Integrable (fun θ => f (-θ)) turn ∧ mean (fun θ => f (-θ)) = mean f := by
  simpa only [zero_sub] using turn_mean_reverse hp hi 0

end UniqueCFT.Cap
end
