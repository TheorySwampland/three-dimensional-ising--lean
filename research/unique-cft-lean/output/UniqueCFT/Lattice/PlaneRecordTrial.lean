module

public import UniqueCFT.Lattice.PlaneMixedLimit
public import UniqueCFT.Entropy.MatrixRecordBit

/-!
# Physical tests for mixed lattice readings

The finite inner and outer tests can both use the unmeasured local
density matrices. The record constraint means exactly that they commute
with multiplication by every indicated binary spin projection.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Entropy.Kosaki PulseWord.Algebra
open QFTModel.Ising3D (CriticalState)

theorem plane_record_test_iff {A L B R : Finset PlaneSite}
    (ha : Disjoint A L) (hb : Disjoint B R)
    (X : Matrix (Pattern (A ∪ L) × Pattern (B ∪ R))
      (Pattern (A ∪ L) × Pattern (B ∪ R)) ℝ) :
    readPair (split ha rfl) (split hb rfl) X = X ↔
      (∀ i : ↥L, Commute X (bitProjection fun z =>
        z.1 ⟨i.val, Finset.mem_union_right A i.prop⟩)) ∧
      (∀ i : ↥R, Commute X (bitProjection fun z =>
        z.2 ⟨i.val, Finset.mem_union_right B i.prop⟩)) :=
  readPair_eq_iff_commute_bits (split ha rfl) (split hb rfl) X

variable {ν : CriticalState} {A L B R : ℕ → Finset PlaneSite}

theorem MixedComparison.of_recordTrials
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} (hΩ : ‖Ω‖ = 1)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hi : RecordInnerTrials (fun n => split (ha n) rfl) (fun n => split (hb n) rfl)
      (fun n => localJoint (planeLaw ν) (hd n)) Ω P Q)
    (ho : RecordOuterTrials (fun n => split (ha n) rfl) (fun n => split (hb n) rfl)
      (fun n => localJoint (planeLaw ν) (hd n)) Ω P Q) :
    MixedComparison ν A L B R (mutualInfo Ω P Q) :=
  MixedComparison.of_trials hΩ ha hb hd hi.trials
    (ho.trials (fun n => localJoint_posSemidef (planeLaw ν) (hd n)))

end UniqueCFT
end
