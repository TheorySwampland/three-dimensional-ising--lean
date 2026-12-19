module

public import StressTensor.IsingIII.StarCore.Interval.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
import Mathlib.Tactic.Linarith

/-! Every finite family of test supports fits in one chronological
double cone, including a family with empty union. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)

/-- Use symmetric tips on the time axis, chosen strictly beyond the
compact set in the sum of time distance and spatial radius. -/
theorem exists_doubleCone_of_compact {K : Set (Point 2)} (hK : IsCompact K) :
    ∃ p q : Point 2, q - p ∈ openFutureCone 2 ∧ K ⊆ doubleCone p q := by
  let ρ : Point 2 → ℝ := fun x => |x 0| + Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have hc : Continuous ρ := by unfold ρ; fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let t := |B| + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (abs_nonneg B) zero_lt_one
  refine ⟨![-t,0,0], ![t,0,0], ?_, ?_⟩
  · rw [StarCore.Interval.future_iff]
    change Real.sqrt ((0 - 0) ^ 2 + (0 - 0) ^ 2) < t - -t
    simpa using add_pos ht ht
  intro x hx
  have hb : |x 0| + Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < t := by
    have hl := (le_abs_self (ρ x)).trans ((Real.norm_eq_abs _).symm.le.trans (hB _ hx))
    exact (hl.trans (le_abs_self _)).trans_lt (lt_add_one _)
  constructor
  · rw [StarCore.Interval.future_iff]
    change Real.sqrt ((x 1 - 0) ^ 2 + (x 2 - 0) ^ 2) < x 0 - -t
    rw [sub_zero, sub_zero]
    linarith only [hb, neg_le_abs (x 0)]
  · rw [StarCore.Interval.future_iff]
    change Real.sqrt ((0 - x 1) ^ 2 + (0 - x 2) ^ 2) < t - x 0
    rw [zero_sub, zero_sub, neg_sq, neg_sq]
    linarith only [hb, le_abs_self (x 0)]

/-- A single cone for all the slots of a compactly supported word. -/
theorem exists_word_doubleCone {n : ℕ} (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ p q : Point 2, q - p ∈ openFutureCone 2 ∧ ∀ i, tsupport ⇑(f i) ⊆ doubleCone p q := by
  have hc : IsCompact (⋃ i, tsupport ⇑(f i)) := isCompact_iUnion fun i => hf i
  obtain ⟨p,q,hpq,hsub⟩ := exists_doubleCone_of_compact hc
  exact ⟨p,q,hpq,Set.iUnion_subset_iff.mp hsub⟩

end StressTensor.IsingIII.WardCharge.Observable.Local
end
