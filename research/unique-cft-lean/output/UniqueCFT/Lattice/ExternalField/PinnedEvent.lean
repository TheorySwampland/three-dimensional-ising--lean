module

public import UniqueCFT.Lattice.ExternalField.PinnedAverage
public import UniqueCFT.Lattice.Mixing.Covariance
import Mathlib.Tactic.FieldSimp

/-!
# Event bounds with two stages of conditioning

First condition the Gibbs law on a prescribed pattern. In this conditional
law the local event inequality holds with a second pattern inserted on
both sides. Writing it without a quotient also handles inconsistent pins.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- Probability under the ordinary finite Gibbs law. -/
def spinProb (J : V → V → ℝ) (g : V → ℝ) (A : Set (V → Bool)) : ℝ :=
  average J g (fun σ => if σ ∈ A then 1 else 0)

variable (J : V → V → ℝ) (g : V → ℝ)

theorem spinProb_eq_sum (A : Set (V → Bool)) :
    spinProb J g A = (∑ σ, if σ ∈ A then mass J g σ else 0) / part J g := by
  simp only [spinProb, average, mul_ite, mul_one, mul_zero]

theorem spinProb_pattern_pos (U : Finset V) (w : ↥U → Bool) :
    0 < spinProb J g (patternEvent U w) := by
  rw [spinProb_eq_sum]
  exact div_pos (pinnedPart_pos J g U w) (part_pos J g)

theorem pinnedProb_eq_div (U : Finset V) (w : ↥U → Bool) (A : Set (V → Bool)) :
    pinnedProb J g U w A =
      spinProb J g (A ∩ patternEvent U w) / spinProb J g (patternEvent U w) := by
  rw [spinProb_eq_sum, spinProb_eq_sum, div_div_div_cancel_right₀ (part_pos J g).ne']
  simp only [pinnedProb, Set.mem_inter_iff, and_comm]

theorem tendsto_pinnedProb (U : Finset V) (w : ↥U → Bool) (A : Set (V → Bool)) :
    Tendsto (fun t => spinProb J (g + patternField U w t) A) atTop
      (𝓝 (pinnedProb J g U w A)) := by
  rw [pinnedProb_eq_pinnedAverage]
  exact tendsto_pinnedAverage J g U w _

variable (S T U : Finset V) (w : ↥U → Bool)

/-- The positive test estimate remains valid in the law with fixed spins. -/
theorem pinnedAverage_mul_le {F H : (V → Bool) → ℝ} (lF : SpinLocal S F) (lH : SpinLocal T H)
    (hF : ∀ σ, 0 ≤ F σ) (hH : ∀ σ, 0 ≤ H σ) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedAverage J g U w (fun σ => F σ * H σ) ≤
      C * pinnedAverage J g U w F * pinnedAverage J g U w H := by
  have ht := tendsto_pinnedAverage J g U w
  apply le_of_tendsto_of_tendsto (ht _) ((tendsto_const_nhds.mul (ht F)).mul (ht H))
  exact Eventually.of_forall fun t => average_mul_le_of_crossRatio (h _) hC lF lH hF hH

/-- Local events under the pinned law compare to their actual marginals. -/
theorem pinnedProb_inter_le {A B : Set (V → Bool)} (lA : EventLocal S A) (lB : EventLocal T B)
    {C : ℝ} (hC : 1 ≤ C) (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedProb J g U w (A ∩ B) ≤ C * pinnedProb J g U w A * pinnedProb J g U w B := by
  simp only [pinnedProb_eq_pinnedAverage]
  refine le_trans (le_of_eq ?_) (pinnedAverage_mul_le J g S T U w lA.indicator lB.indicator
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num) hC h)
  apply congrArg (pinnedAverage J g U w)
  funext σ
  by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [ha, hb]

/-- Insert a fixed additional pattern in the ordinary, unconditioned law. -/
theorem spinProb_inter_pattern_le {A B : Set (V → Bool)} (lA : EventLocal S A)
    (lB : EventLocal T B) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    spinProb J g ((A ∩ B) ∩ patternEvent U w) * spinProb J g (patternEvent U w) ≤
      C * spinProb J g (A ∩ patternEvent U w) * spinProb J g (B ∩ patternEvent U w) := by
  have he := pinnedProb_inter_le J g S T U w lA lB hC h
  simp only [pinnedProb_eq_div] at he
  have hp := spinProb_pattern_pos J g U w
  field_simp at he
  exact he

/-- In a pinned law, insert a further prescribed pattern on both sides.
The constant is that for the original graph. All pinning sets are allowed,
including overlapping ones with incompatible patterns. -/
theorem pinnedProb_inter_pattern_le (M : Finset V) (v : ↥M → Bool)
    {A B : Set (V → Bool)} (lA : EventLocal S A) (lB : EventLocal T B)
    {C : ℝ} (hC : 1 ≤ C) (h : ∀ f, CrossRatioBound (blockWeight J f S T) C) :
    pinnedProb J g U w ((A ∩ B) ∩ patternEvent M v) * pinnedProb J g U w (patternEvent M v) ≤
      C * pinnedProb J g U w (A ∩ patternEvent M v) * pinnedProb J g U w (B ∩ patternEvent M v) := by
  have ht := tendsto_pinnedProb J g U w
  apply le_of_tendsto_of_tendsto ((ht _).mul (ht _))
    ((tendsto_const_nhds.mul (ht _)).mul (ht _))
  exact Eventually.of_forall fun t =>
    spinProb_inter_pattern_le J (g + patternField U w t) S T M v lA lB hC h

end UniqueCFT.Mixing
end
