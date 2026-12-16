module

public import UniqueCFT.Analysis.Rigidity.Arc.LocalBranch

/-! Normalize in the fraction field of the local curve. No module
finiteness for the normalization itself is required. Only the quotients
by nonzero elements of the original ring enter the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

theorem normalized_branch (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [IsLocalRing A] [Ring.DimensionLEOne A]
    (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x)
    (hf : ∀ a : A, a ≠ 0 → Module.Finite ℂ
      (integralClosure A (FractionRing A) ⧸
        Ideal.span {algebraMap A (integralClosure A (FractionRing A)) a})) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : IsDomain B)
      (_ : IsDiscreteValuationRing B) (f : A →ₐ[ℂ] B), IsLocalHom f ∧ Function.Injective f ∧
      ∀ y : B, ∃ c : ℂ, y - algebraMap ℂ B c ∈ maximalIdeal B := by
  let K := FractionRing A
  let B := integralClosure A K
  have : IsDedekindDomain B := normalized_dedekind A K hf
  have hi : Function.Injective (algebraMap A B) := by
    intro y z h
    exact IsFractionRing.injective A K (congrArg (fun b : B => (b:K)) h)
  exact branch_of_dedekind hi x hx hn (hf x hx)

end UniqueCFT.Rigidity.Arc
end
