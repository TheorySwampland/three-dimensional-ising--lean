module

public import UniqueCFT.Lattice.ExternalField.PinnedEvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reverse comparison under pinning

The opposite ordering of a minor controls the product of the two
marginals by the actual joint probability. The same constant applies
before and after conditioning on the two prescribed patterns.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

private theorem product_lower_raw {A B : Type*} [Fintype A] [Fintype B]
    {P : A → B → ℝ} {C : ℝ} (h : CrossRatioBound P C)
    (f : A → ℝ) (k : B → ℝ) (hf : ∀ a, 0 ≤ f a) (hk : ∀ b, 0 ≤ k b) :
    (∑ a, (∑ b, P a b) * f a) * (∑ b, (∑ a, P a b) * k b) ≤
      C * ((∑ a, ∑ b, P a b * (f a * k b)) * (∑ a, ∑ b, P a b)) := by
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have he := mul_le_mul_of_nonneg_right (h.entry_lower a b) (mul_nonneg (hf a) (hk b))
  convert he using 1 <;> ring

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (S T U : Finset V) (w : ↥U → Bool)

theorem average_product_lower {F H : (V → Bool) → ℝ}
    (lF : SpinLocal S F) (lH : SpinLocal T H) (hF : ∀ σ, 0 ≤ F σ) (hH : ∀ σ, 0 ≤ H σ)
    {C : ℝ} (h : CrossRatioBound (blockWeight J g S T) C) :
    average J g F * average J g H ≤ C * average J g (fun σ => F σ * H σ) := by
  have hr := product_lower_raw h (fun u => F (extendSpin S u)) (fun v => H (extendSpin T v))
    (fun _ => hF _) (fun _ => hH _)
  rw [blockWeight_left, blockWeight_right, blockWeight_test J g S T
    (fun a b => F (extendSpin S a) * H (extendSpin T b)), blockWeight_total] at hr
  simp only [lF.factor, lH.factor] at hr
  have hp := part_pos J g
  unfold average
  field_simp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hr

theorem pinnedAverage_product_lower {F H : (V → Bool) → ℝ}
    (lF : SpinLocal S F) (lH : SpinLocal T H) (hF : ∀ σ, 0 ≤ F σ) (hH : ∀ σ, 0 ≤ H σ)
    {C : ℝ} (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedAverage J g U w F * pinnedAverage J g U w H ≤
      C * pinnedAverage J g U w (fun σ => F σ * H σ) := by
  have ht := tendsto_pinnedAverage J g U w
  apply le_of_tendsto_of_tendsto ((ht F).mul (ht H)) (tendsto_const_nhds.mul (ht _))
  exact Eventually.of_forall fun t =>
    average_product_lower J (g + patternField U w t) S T lF lH hF hH (h _)

/-- The reverse of `pinnedProb_inter_le` with the same constant. -/
theorem pinnedProb_mul_le {A B : Set (V → Bool)} (lA : EventLocal S A) (lB : EventLocal T B)
    {C : ℝ} (_hC : 1 ≤ C) (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedProb J g U w A * pinnedProb J g U w B ≤ C * pinnedProb J g U w (A ∩ B) := by
  simp only [pinnedProb_eq_pinnedAverage]
  refine (pinnedAverage_product_lower J g S T U w lA.indicator lB.indicator
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num) h).trans_eq ?_
  apply congrArg (C * ·)
  apply congrArg (pinnedAverage J g U w)
  funext σ
  by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [ha, hb]

theorem spinProb_mul_pattern_le {A B : Set (V → Bool)} (lA : EventLocal S A)
    (lB : EventLocal T B) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    spinProb J g (A ∩ patternEvent U w) * spinProb J g (B ∩ patternEvent U w) ≤
      C * spinProb J g ((A ∩ B) ∩ patternEvent U w) * spinProb J g (patternEvent U w) := by
  have he := pinnedProb_mul_le J g S T U w lA lB hC h
  simp only [pinnedProb_eq_div] at he
  have hp := spinProb_pattern_pos J g U w
  field_simp at he
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he

/-- A second fixed pattern may be inserted without dividing by its
probability. Incompatible pinning events are included. -/
theorem pinnedProb_mul_pattern_le (M : Finset V) (v : ↥M → Bool)
    {A B : Set (V → Bool)} (lA : EventLocal S A) (lB : EventLocal T B)
    {C : ℝ} (hC : 1 ≤ C) (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedProb J g U w (A ∩ patternEvent M v) * pinnedProb J g U w (B ∩ patternEvent M v) ≤
      C * pinnedProb J g U w ((A ∩ B) ∩ patternEvent M v) * pinnedProb J g U w (patternEvent M v) := by
  have ht := tendsto_pinnedProb J g U w
  apply le_of_tendsto_of_tendsto ((ht _).mul (ht _))
    ((tendsto_const_nhds.mul (ht _)).mul (ht _))
  exact Eventually.of_forall fun t =>
    spinProb_mul_pattern_le J (g + patternField U w t) S T M v lA lB hC h

end UniqueCFT.Mixing
end
