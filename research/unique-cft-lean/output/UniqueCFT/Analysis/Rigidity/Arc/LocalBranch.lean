module

public import UniqueCFT.Analysis.Rigidity.Arc.BranchResidue

/-! A maximal ideal above the closed point is nonzero as soon as
the original local ring has a nonzero nonunit. Localize the
normalization there to obtain a complex discrete valuation ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

variable {A B : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]

theorem branch_map [IsDomain B] (Q : Ideal B) [Q.IsMaximal] (he : Q.under A = maximalIdeal A)
    (hi : Function.Injective (algebraMap A B)) :
    ∃ f : A →ₐ[ℂ] Localization.AtPrime Q, IsLocalHom f ∧ Function.Injective f := by
  let f := (IsScalarTower.toAlgHom ℂ B (Localization.AtPrime Q)).comp
    (IsScalarTower.toAlgHom ℂ A B)
  refine ⟨f,⟨?_⟩,(IsLocalization.injective (Localization.AtPrime Q)
    Q.primeCompl_le_nonZeroDivisors).comp hi⟩
  intro x hx
  by_contra hn
  have hm : algebraMap A B x ∈ Q := by
    change x ∈ Q.under A
    rw [he,mem_maximalIdeal,mem_nonunits_iff]
    exact hn
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q
    (algebraMap A B x)).mp hx hm

theorem branch_of_dedekind [IsDedekindDomain B] [Algebra.IsIntegral A B]
    (hi : Function.Injective (algebraMap A B)) (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x)
    (hf : Module.Finite ℂ (B ⧸ Ideal.span {algebraMap A B x})) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra ℂ D) (_ : IsDomain D)
      (_ : IsDiscreteValuationRing D) (f : A →ₐ[ℂ] D), IsLocalHom f ∧ Function.Injective f ∧
      ∀ y : D, ∃ c : ℂ, y - algebraMap ℂ D c ∈ maximalIdeal D := by
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (maximalIdeal A)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hm : algebraMap A B x ∈ Q := by
    change x ∈ Q.under A
    rw [he,mem_maximalIdeal,mem_nonunits_iff]
    exact hn
  have hq : Q ≠ ⊥ := Q.ne_bot_iff.mpr ⟨_,hm,(map_ne_zero_iff _ hi).mpr hx⟩
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    B hq (Localization.AtPrime Q)
  obtain ⟨f,hf',hi'⟩ := branch_map Q he hi
  exact ⟨Localization.AtPrime Q,inferInstance,inferInstance,inferInstance,hd,
    f,hf',hi',branch_constants Q hm hf⟩

end UniqueCFT.Rigidity.Arc
end
