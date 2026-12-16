module

public import UniqueCFT.Analysis.Rigidity.Arc.FiniteNormalization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The residue at a maximal ideal of the normalization is a quotient
of a finite-dimensional principal quotient. Over the complex numbers
this forces every residue class to be constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem residue_finite (Q : Ideal B) [Q.IsMaximal] {x : B} (hx : x ∈ Q)
    (hf : Module.Finite ℂ (B ⧸ Ideal.span {x})) :
    Module.Finite ℂ Q.ResidueField := by
  let J := Ideal.span ({x} : Set B)
  have hj : J ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hx
  let f := IsScalarTower.toAlgHom ℂ B Q.ResidueField
  let g := Ideal.Quotient.liftₐ J f (fun _ h => Ideal.algebraMap_residueField_eq_zero.mpr (hj h))
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨z,rfl⟩ := Q.algebraMap_residueField_surjective y
    exact ⟨Ideal.Quotient.mk J z,rfl⟩
  exact Module.Finite.of_surjective g.toLinearMap hs

theorem branch_constants (Q : Ideal B) [Q.IsMaximal] {x : B} (hx : x ∈ Q)
    (hf : Module.Finite ℂ (B ⧸ Ideal.span {x})) :
    ∀ y : Localization.AtPrime Q, ∃ c : ℂ, y - algebraMap ℂ (Localization.AtPrime Q) c ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  have := residue_finite Q hx hf
  intro y
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := Q.ResidueField)).surjective (IsLocalRing.residue _ y)
  refine ⟨c,?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero]
  rw [IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime Q) Q.ResidueField] at hc
  exact hc.symm

end UniqueCFT.Rigidity.Arc
end
