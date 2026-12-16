module

public import UniqueCFT.Lattice.Strip.Window.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing a thin band from the conditioning data.

The two conditional likelihoods have a common upper bound. Multiplying
each by the appropriate reciprocal band likelihood makes them equal.
The L¹ cost of removal therefore follows directly from variation of the
two finite labels under the corresponding pinned laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι : Type*} [DecidableEq ι] {ν : ProbabilityMeasure (ι → Bool)}
    {S E B F : Finset ι} {C δ : ℝ}

theorem variation_comm (ν : ProbabilityMeasure (ι → Bool)) (S B : Finset ι) :
    variation ν S B = variation ν B S := by
  unfold variation
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Transfer.pair_comm, mul_comm]

theorem inverse_error (h : Positive ν) (hd : Disjoint S B)
    (hv : ∀ e : Pattern E, variation (PinnedLaw ν e) B S ≤ δ) :
    (∫ x, |1 - (ratio ν S E B x)⁻¹| ∂ν.toMeasure) ≤ δ := by
  refine (inverse_variation E h hd).trans ?_
  calc
    _ ≤ ∑ e : Pattern E, weight ν e * δ := by
      apply Finset.sum_le_sum
      intro e _
      rw [variation_comm]
      exact mul_le_mul_of_nonneg_left (hv e) (weight_nonneg ν e)
    _ = _ := by rw [← Finset.sum_mul, sum_weight, one_mul]

theorem remove_identity (h : Positive ν) (S E B F : Finset ι) (x : ι → Bool) :
    ratio ν S (E ∪ B) F x * (ratio ν S (E ∪ F) B x)⁻¹ =
      ratio ν S E F x * (ratio ν S E B x)⁻¹ := by
  have ht := (given_pos h S (E ∪ (B ∪ F)) x).ne'
  have he := (given_pos h S E x).ne'
  simp only [ratio, inv_div, Finset.union_assoc, Finset.union_comm F B]
  field_simp

theorem remove_pointwise (h : Positive ν) (x : ι → Bool)
    (hu : ratio ν S (E ∪ B) F x ≤ C) (hv : ratio ν S E F x ≤ C) :
    |ratio ν S (E ∪ B) F x - ratio ν S E F x| ≤
      C * (|1 - (ratio ν S (E ∪ F) B x)⁻¹| + |1 - (ratio ν S E B x)⁻¹|) := by
  have he : ratio ν S (E ∪ B) F x - ratio ν S E F x =
      ratio ν S (E ∪ B) F x * (1 - (ratio ν S (E ∪ F) B x)⁻¹) -
        ratio ν S E F x * (1 - (ratio ν S E B x)⁻¹) := by
    rw [mul_sub, mul_sub, remove_identity h]
    ring
  rw [he, mul_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (ratio_pos h _ _ _ _), abs_of_pos (ratio_pos h _ _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

theorem remove_band (h : Positive ν) (hd : Disjoint S B)
    (hu : ∀ x, ratio ν S (E ∪ B) F x ≤ C) (hv : ∀ x, ratio ν S E F x ≤ C)
    (h₁ : ∀ e : Pattern (E ∪ F), variation (PinnedLaw ν e) B S ≤ δ)
    (h₂ : ∀ e : Pattern E, variation (PinnedLaw ν e) B S ≤ δ) :
    (∫ x, |ratio ν S (E ∪ B) F x - ratio ν S E F x| ∂ν.toMeasure) ≤ 2 * C * δ := by
  have hc := (ratio_pos h S E F (fun _ => false)).le.trans (hv _)
  have hi := ((integrable_ratio ν (E ∪ B) S F id).sub (integrable_ratio ν E S F id)).abs
  have hj := integrable_ratio ν (E ∪ F) S B (fun r => |1 - r⁻¹|)
  have hk := integrable_ratio ν E S B (fun r => |1 - r⁻¹|)
  refine (integral_mono hi ((hj.add hk).const_mul C)
    (fun x => remove_pointwise h x (hu x) (hv x))).trans ?_
  simp only [integral_const_mul, Pi.add_apply, integral_add hj hk]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (inverse_error h hd h₁) (inverse_error h hd h₂)) hc).trans_eq (by ring)

end Likelihood

end UniqueCFT.StripWindow
end
