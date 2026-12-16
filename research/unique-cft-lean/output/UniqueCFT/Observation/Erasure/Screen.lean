module

public import UniqueCFT.Observation.Erasure.Estimate
import Mathlib.Tactic.Ring

/-!
Two-step erasure and restoration. The event comparison runs in both
directions. A normalized cluster mass needs only an averaged fourth
moment on the erased side. Combining the hit and mass inequalities loses
the fourth power of the single Hölder exponent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure.Experiment

open MeasureTheory Real Filter UniqueCFT.Observation

open Mixture ProbabilityTheory
open scoped RealInnerProductSpace

variable {B Ω Ω' E : Type*} [MeasurableSpace B] [Fintype Ω] [Fintype Ω']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Experiment B Ω Ω' E)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ρ : Measure B} [IsProbabilityMeasure ρ]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']

variable {g : B × E → ℝ} {K p : ℝ}

variable {A} {W H M : Ω → Ω' → ℝ}

/-- Forward event transfer, with a fractional power loss at each of the
likelihood change and the overlap change. -/
theorem Estimates.event_le_erased (h : A.Estimates ρ g p K)
    (h0 : ∀ i j, 0 ≤ W i j) (h1 : ∀ i j, W i j ≤ 1) :
    (∫ z, g z * A.full W z ∂ρ.prod (stdGaussian E)) ≤
      K ^ 2 * (∫ b, A.erased W b ∂ρ) ^ (rate p ^ 2) := by
  have hd := h.data.event_le h.order h.constant
    (Eventually.of_forall (A.full_nonneg W h0)) (Eventually.of_forall (A.full_le_one W h1))
    (A.measurable_full W).aemeasurable (A.integrable_model_full W)
  have ht := h.overlap.tilt_event h.order h.constant
    (f := fun z => W z.2.1 z.2.2)
    (Eventually.of_forall fun _ => h0 _ _) (Eventually.of_forall fun _ => h1 _ _)
    (A.integrable_test W)
  rw [A.integral_model_full_eq] at hd
  rw [sq, sq, ← A.integral_test W]
  exact power_comp hd ht (zero_le_one.trans h.constant) h.constant
    (integral_nonneg fun z => mul_nonneg (A.tilt_pos z).le (h0 _ _))
    (integral_nonneg fun _ => h0 _ _) (rate_pos h.order).le (rate_lt_one h.order).le

/-- Reverse event transfer from erased data to complete data. -/
theorem Estimates.erased_le_event (h : A.Estimates ρ g p K)
    (h0 : ∀ i j, 0 ≤ W i j) (h1 : ∀ i j, W i j ≤ 1) :
    (∫ b, A.erased W b ∂ρ) ≤
      K ^ 2 * (∫ z, g z * A.full W z ∂ρ.prod (stdGaussian E)) ^ (rate p ^ 2) := by
  have hd := h.data.symm.event_le h.order h.constant
    (Eventually.of_forall (A.full_nonneg W h0)) (Eventually.of_forall (A.full_le_one W h1))
    (A.measurable_full W).aemeasurable (A.integrable_weight_full W h.input.integrable)
  have ht := h.overlap.untilt_event h.order h.constant
    (f := fun z => W z.2.1 z.2.2)
    (Eventually.of_forall fun _ => h0 _ _) (Eventually.of_forall fun _ => h1 _ _)
    (A.integrable_test W).aemeasurable (A.integrable_tilt_test W)
  rw [A.integral_model_full_eq] at hd
  rw [sq, sq, ← A.integral_test W]
  exact power_comp ht hd (zero_le_one.trans h.constant) h.constant
    (integral_nonneg fun z => mul_nonneg (A.tilt_pos z).le (h0 _ _))
    (integral_nonneg_of_ae (h.input.positive.mono fun z hz =>
      mul_nonneg hz.le (A.full_nonneg W h0 z))) (rate_pos h.order).le (rate_lt_one h.order).le

/-- Reverse transfer for a nonnegative test without a fixed pointwise bound. -/
theorem Estimates.erased_le_mass (h : A.Estimates ρ g p K)
    (h0 : ∀ i j, 0 ≤ M i j)
    (h4 : (∫ b, A.erased (fun i j => M i j ^ 4) b ∂ρ) ≤ K) :
    (∫ b, A.erased M b ∂ρ) ≤
      K ^ 2 * (∫ z, g z * A.full M z ∂ρ.prod (stdGaussian E)) ^ (rate p ^ 2) := by
  have hd := h.data.mass_le h.order h.constant
    (Eventually.of_forall (A.full_nonneg M h0)) (A.measurable_full M).aemeasurable
    (A.integrable_weight_full M h.input.integrable) (h.model_full_square h4)
  have ht := h.overlap.untilt_mass h.order h.constant (m := fun z => M z.2.1 z.2.2)
    (Eventually.of_forall fun _ => h0 _ _) (A.integrable_tilt_test M)
    ⟨Eventually.of_forall fun _ => by positivity, A.integrable_test (fun i j => M i j ^ 4),
      (A.integral_test (fun i j => M i j ^ 4)).trans_le h4⟩
  rw [A.integral_model_full_eq] at hd
  rw [sq, sq, ← A.integral_test M]
  exact power_comp ht hd (zero_le_one.trans h.constant) h.constant
    (integral_nonneg fun z => mul_nonneg (A.tilt_pos z).le (h0 _ _))
    (integral_nonneg_of_ae (h.input.positive.mono fun z hz =>
      mul_nonneg hz.le (A.full_nonneg M h0 z))) (rate_pos h.order).le (rate_lt_one h.order).le

/-- If the erased hit is controlled by the erased mass, the same comparison
holds after restoring the common observation with a power `(1-1/p)^4`. -/
theorem Estimates.hit_le_mass (h : A.Estimates ρ g p K) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ i j, 0 ≤ H i j) (hH' : ∀ i j, H i j ≤ 1) (hM : ∀ i j, 0 ≤ M i j)
    (h4 : (∫ b, A.erased (fun i j => M i j ^ 4) b ∂ρ) ≤ K)
    (hh : (∫ b, A.erased H b ∂ρ) ≤ C * (∫ b, A.erased M b ∂ρ)) :
    (∫ z, g z * A.full H z ∂ρ.prod (stdGaussian E)) ≤
      (K ^ 2 * (C * K ^ 2)) *
        (∫ z, g z * A.full M z ∂ρ.prod (stdGaussian E)) ^ (rate p ^ 4) := by
  have hK := h.constant
  have h0 := zero_le_one.trans hC
  have hmid := hh.trans (mul_le_mul_of_nonneg_left (h.erased_le_mass hM h4) h0)
  rw [← mul_assoc] at hmid
  have hd := h.event_le_erased hH hH'
  have hD := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := 2) hK)
  have he : 0 ≤ ∫ b, A.erased H b ∂ρ :=
    integral_nonneg fun b => pairMean_nonneg _ _ H (A.hP b) (A.hQ b) hH
  have hm : 0 ≤ ∫ z, g z * A.full M z ∂ρ.prod (stdGaussian E) :=
    integral_nonneg_of_ae (h.input.positive.mono fun z hz => mul_nonneg hz.le (A.full_nonneg M hM z))
  have hr := pow_le_one₀ (rate_pos h.order).le (rate_lt_one h.order).le (n := 2)
  rw [show rate p ^ 4 = rate p ^ 2 * rate p ^ 2 by ring]
  exact power_comp hd hmid (sq_nonneg _) hD he hm (sq_nonneg _) hr

end UniqueCFT.Erasure.Experiment
end
