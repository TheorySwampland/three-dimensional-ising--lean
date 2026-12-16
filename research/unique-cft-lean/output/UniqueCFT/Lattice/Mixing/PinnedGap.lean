module

public import UniqueCFT.Lattice.ExternalField.PinnedEvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Centered probability comparisons with two successive sets of pins

The first record is fixed in the law. The second is a fiber of a growing
observed record. Neither record is required to have disjoint support from
the test events. Inconsistent values contribute zero.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (S T K : Finset V) (w : ↥K → Bool) {ε : ℝ} {A B : Set (V → Bool)}

theorem spinProb_gap (lA : EventLocal S A) (lB : EventLocal T B)
    (he : 0 ≤ ε) (h : CrossRatioBound (blockWeight J g S T) (1 + ε)) :
    |spinProb J g (A ∩ B) - spinProb J g A * spinProb J g B| ≤
      ε * spinProb J g A * spinProb J g B := by
  have hh := covariance_of_crossRatio h (le_add_of_nonneg_right he) lA.indicator lB.indicator
  have hm : (fun σ : V → Bool => (if σ ∈ A then (1 : ℝ) else 0) *
      (if σ ∈ B then 1 else 0)) = (fun σ => @ite ℝ (σ ∈ A ∩ B) (Classical.propDecidable _) 1 0) := by
    funext σ
    by_cases ha : σ ∈ A <;> by_cases hb : σ ∈ B <;> simp [ha, hb]
  rw [hm, add_sub_cancel_left] at hh
  simpa only [apply_ite abs, abs_one, abs_zero, spinProb] using hh

theorem pinnedProb_gap (lA : EventLocal S A) (lB : EventLocal T B)
    (he : 0 ≤ ε) (h : ∀ f, CrossRatioBound (blockWeight J f S T) (1 + ε)) :
    |pinnedProb J g K w (A ∩ B) - pinnedProb J g K w A * pinnedProb J g K w B| ≤
      ε * pinnedProb J g K w A * pinnedProb J g K w B := by
  have ht := tendsto_pinnedProb J g K w
  apply le_of_tendsto_of_tendsto ((ht _).sub ((ht _).mul (ht _))).abs
    (((ht _).const_mul ε).mul (ht _))
  exact Eventually.of_forall fun _ => spinProb_gap _ _ _ _ lA lB he (h _)

private theorem clear_gap {p q r z : ℝ} (hz : 0 < z)
    (h : |p / z - q / z * (r / z)| ≤ ε * (q / z) * (r / z)) :
    |p * z - q * r| ≤ ε * (q * r) := by
  rw [div_mul_div_comm, ← mul_div_mul_right p z hz.ne', ← sub_div,
    abs_div, abs_of_pos (mul_pos hz hz), mul_assoc ε, div_mul_div_comm,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (mul_pos hz hz)] at h
  exact h

theorem spinProb_record_gap (lA : EventLocal S A) (lB : EventLocal T B)
    (he : 0 ≤ ε) (h : ∀ f, CrossRatioBound (blockWeight J f S T) (1 + ε)) :
    |spinProb J g ((A ∩ B) ∩ patternEvent K w) * spinProb J g (patternEvent K w) -
      spinProb J g (A ∩ patternEvent K w) * spinProb J g (B ∩ patternEvent K w)| ≤
      ε * (spinProb J g (A ∩ patternEvent K w) * spinProb J g (B ∩ patternEvent K w)) := by
  have hh := pinnedProb_gap J g S T K w lA lB he h
  simp only [pinnedProb_eq_div] at hh
  exact clear_gap (spinProb_pattern_pos _ _ _ _) hh

/-- The cost is independent of the previously observed pattern and the
initial pinning, even if the two specify inconsistent values. -/
theorem pinnedProb_record_gap (M : Finset V) (v : ↥M → Bool)
    (lA : EventLocal S A) (lB : EventLocal T B)
    (he : 0 ≤ ε) (h : ∀ f, CrossRatioBound (blockWeight J f S T) (1 + ε)) :
    |pinnedProb J g K w ((A ∩ B) ∩ patternEvent M v) * pinnedProb J g K w (patternEvent M v) -
      pinnedProb J g K w (A ∩ patternEvent M v) * pinnedProb J g K w (B ∩ patternEvent M v)| ≤
      ε * (pinnedProb J g K w (A ∩ patternEvent M v) * pinnedProb J g K w (B ∩ patternEvent M v)) := by
  have ht := tendsto_pinnedProb J g K w
  apply le_of_tendsto_of_tendsto (((ht _).mul (ht _)).sub ((ht _).mul (ht _))).abs
    (((ht _).mul (ht _)).const_mul ε)
  exact Eventually.of_forall fun _ => spinProb_record_gap _ _ S T M v lA lB he h

end UniqueCFT.Mixing

end
