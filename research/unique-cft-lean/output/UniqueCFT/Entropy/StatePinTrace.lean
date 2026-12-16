module

public import UniqueCFT.Entropy.StatePin
public import UniqueCFT.Entropy.StateTrace
import Mathlib.Tactic.Ring

/-! Conditioning a square-root state on a measured pattern selects its
corresponding diagonal block. The formulas include outcomes of weight zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {k s u : Finset ι} (ν : ProbabilityMeasure (ι → Bool))

theorem weight_mul_overlap (p : Pattern k) (E F : Set (ι → Bool)) :
    weight ν p * (Real.sqrt ((PinnedLaw ν p).toMeasure.real E) *
      Real.sqrt ((PinnedLaw ν p).toMeasure.real F)) =
      Real.sqrt (ν.toMeasure.real (cylinder p ∩ E)) *
        Real.sqrt (ν.toMeasure.real (cylinder p ∩ F)) := by
  rw [← weight_mul_pinned_apply, ← weight_mul_pinned_apply,
    Real.sqrt_mul (weight_nonneg ν p), Real.sqrt_mul (weight_nonneg ν p)]
  calc
    _ = (Real.sqrt (weight ν p) * Real.sqrt (weight ν p)) *
        (Real.sqrt ((PinnedLaw ν p).toMeasure.real E) *
        Real.sqrt ((PinnedLaw ν p).toMeasure.real F)) := by rw [Real.mul_self_sqrt (weight_nonneg ν p)]
    _ = _ := by ring

variable [DecidableEq ι]

theorem weight_mul_reduction_pinned (U : Finset ι)
    (hd : Disjoint k s) (hu : k ∪ s = u) (p : Pattern k) (x y : Pattern s) :
    weight ν p * reduction (PinnedLaw ν p) s ((U \ k) \ s) x y =
      reduction ν u (U \ u) ((split hd hu).symm (p, x)) ((split hd hu).symm (p, y)) := by
  have he : (U \ k) \ s = U \ u := by
    rw [← hu]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he, reduction_apply, Finset.mul_sum, reduction_apply]
  simp only [weight_mul_overlap, cylinder_split_symm, Set.inter_assoc]

theorem weight_mul_reduction_with_pins {U : Finset ι} (hU : u ⊆ U)
    (hd : Disjoint k s) (hu : k ∪ s = u) (p : Pattern k) (x y : Pattern s) :
    weight ν p * reduction (PinnedLaw ν p) s (U \ s) x y =
      reduction ν u (U \ u) ((split hd hu).symm (p, x)) ((split hd hu).symm (p, y)) := by
  rw [reduction_marginal _ hd.symm ((Finset.union_comm _ _).trans hu) hU,
    Finset.mul_sum, Finset.sum_eq_single p]
  · simp only [split_symm_swap hd hu, reduction_apply, Finset.mul_sum, weight_mul_overlap,
      cylinder_split_symm, ← Set.inter_assoc, Set.inter_self]
  · intro q _ hqp
    have he : cylinder p ∩ cylinder q = ∅ := by
      apply Set.disjoint_iff_inter_eq_empty.mp
      exact Set.disjoint_left.mpr fun _ hp hq => hqp ((Eq.symm hq).trans hp)
    simp only [split_symm_swap hd hu, reduction_apply, Finset.mul_sum, weight_mul_overlap,
      cylinder_split_symm, ← Set.inter_assoc, he, Set.empty_inter, measureReal_empty,
      Real.sqrt_zero, zero_mul, Finset.sum_const_zero]
  · simp

theorem weight_mul_localState_pinned (hd : Disjoint k s) (hu : k ∪ s = u)
    (p : Pattern k) (x y : Pattern s) :
    weight ν p * localState (PinnedLaw ν p) s x y =
      localState ν u ((split hd hu).symm (p, x)) ((split hd hu).symm (p, y)) := by
  apply tendsto_nhds_unique ((tendsto_reduction_apply (PinnedLaw ν p) x y).const_mul
    (weight ν p))
  refine (tendsto_reduction_apply ν _ _).congr' ?_
  filter_upwards [eventually_ge_atTop u] with U hU
  exact (weight_mul_reduction_with_pins ν hU hd hu p x y).symm

end UniqueCFT.Entropy
end
