module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Transfer the Euclidean moments and the OS II growth estimate from the
Atlas tangent to the test classes of the forward reconstruction theorem. -/

@[expose] public section
noncomputable section
namespace IsingI

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- Closed support inside the ordered region implies flatness outside it.
The reflected tensor supplied by flat positivity agrees pointwise with any
given tensor, so the zero branch of `flatOrZero` is never used. -/
theorem interiorPositiveTime_of_flat {d : ℕ} {S : SchwingerFamily d}
    (h : E2.FlatPositiveTime S) : E2.InteriorPositiveTime S := by
  intro F hF H hH
  have hflat (n : ℕ) : IsPositiveTimeTest (F.funcs n) := by
    intro k x hx
    exact Function.notMem_support.mp fun hk => hx (hF n (support_iteratedFDeriv_subset k hk))
  obtain ⟨K, hK, _, hpos⟩ := h F hflat
  have heq : (fun n m => flatOrZero (H n m)) = K := by
    funext n m
    have ht : H n m = (K n m).val :=
      SchwartzMap.ext fun x => (hH n m x).trans (hK n m x).symm
    have hvan : VanishesOnDiagonal (K n m).val := (K n m).property
    rw [ht, flatOrZero]
    exact dite_eq_left hvan
  rw [heq]
  exact hpos

/-- Keep every entry and the truncation degree of a Borchers sequence when
applying the reflection positivity of the Atlas family. -/
theorem flatPositiveTime {d : ℕ} [NeZero d]
    (S : ConstructiveQFT.OsterwalderSchraderAxiom.OsterwalderSchraderFamily d) :
    E2.FlatPositiveTime S.S := by
  intro F hF
  exact S.E2_reflection_positive ⟨F.funcs, F.bound, F.bound_spec⟩ hF

/-- Use the same Schwinger functionals in every arity. Clustering for
admissible Schwartz products is supplied separately. -/
def osFamily {d : ℕ} [NeZero d]
    (S : ConstructiveQFT.OsterwalderSchraderAxiom.OsterwalderSchraderFamily d)
    (hc : E4.Schwartz S.S) : OS d E2.InteriorPositiveTime E4.Schwartz where
  S := S.S
  E0_tempered := S.E0_tempered
  E0_linear := S.E0_linear
  E0_reality := S.E0_reality
  E1_translation_invariant := S.E1_translation_invariant
  E1_rotation_invariant := S.E1_rotation_invariant
  E2_reflection_positive := interiorPositiveTime_of_flat (flatPositiveTime S)
  E3_symmetric := S.E3_symmetric
  E4_cluster := hc

/-- The distributions on all joint tests still represent the moments of
the same law. Normalization and the positive-arity bound together give E0′. -/
theorem schwingerFamilyOf {μ : FieldLaw} {M : MomentDistribution}
    (S : ConstructiveQFT.OsterwalderSchraderAxiom.OsterwalderSchraderFamily 2)
    (hr : RepresentsFieldMoments μ M) (he : IsEuclideanInvariant M)
    (hs : ∀ n (f : ZeroTest 2 n), S.S n f = M n f.val)
    (hg : LinearGrowth S.S) (hc : E4.Schwartz S.S) :
    IsSchwingerFamilyOf μ (osFamily S hc) :=
  ⟨M, hr, he, hs, S.normalized, hg⟩

/-- Transport an Atlas OS witness when its Schwinger family clusters for
Schwartz products. The full moment distributions and the law are unchanged. -/
theorem hasOSMoments_of_cluster {μ : FieldLaw}
    (h : ConstructiveQFT.Model.Ising3D.ScalingLimit.HasOSMoments μ)
    (hc : ∀ (M : MomentDistribution)
      (S : ConstructiveQFT.OsterwalderSchraderAxiom.OsterwalderSchraderFamily 2),
      RepresentsFieldMoments μ M → IsEuclideanInvariant M →
      (∀ n (f : ZeroTest 2 n), S.S n f = M n f.val) → LinearGrowth S.S → E4.Schwartz S.S) :
    HasOSMoments μ := by
  obtain ⟨M, S, hr, he, hs, hg⟩ := h
  exact ⟨_, schwingerFamilyOf S hr he hs hg (hc M S hr he hs hg)⟩

end IsingI
end
