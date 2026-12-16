module

public import UniqueCFT.Analysis.Rigidity.Arc.Normalization
public import UniqueCFT.Analysis.Rigidity.Arc.Length

/-! A one-dimensional complex local domain has a branch on which
every nonzero element survives. Its residue field remains the ground
field, including when the normalization is not known to be finite
over the original ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

theorem exists_dvr (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] [Ring.DimensionLEOne A]
    (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x)
    (hr : ∀ y : A, ∃ c : ℂ, y - algebraMap ℂ A c ∈ maximalIdeal A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : IsDomain B)
      (_ : IsDiscreteValuationRing B) (f : A →ₐ[ℂ] B), IsLocalHom f ∧ Function.Injective f ∧
      ∀ y : B, ∃ c : ℂ, y - algebraMap ℂ B c ∈ maximalIdeal B :=
  normalized_branch A x hx hn
    (fun _ ha => finite_quotient hr (integralClosure A (FractionRing A)) ha)

end UniqueCFT.Rigidity.Arc
end
