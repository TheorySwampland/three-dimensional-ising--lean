module

public import UniqueCFT.Field.GNS.Translation

/-! The GNS translation group as surjective Hilbert-space isometries.
This form is convenient for conjugating bounded local algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

def translationUnitary (a : Point d) : space R ≃ₗᵢ[ℂ] space R where
  toLinearEquiv := {
    (translation R a).toLinearMap with
    invFun := translation R (-a)
    left_inv := by
      intro x
      change translation R (-a) (translation R a x) = _
      rw [← ContinuousLinearMap.comp_apply, ← translation_add, neg_add_cancel,
        translation_zero, one_apply_eq_self]
    right_inv := by
      intro x
      change translation R a (translation R (-a) x) = _
      rw [← ContinuousLinearMap.comp_apply, ← translation_add, add_neg_cancel,
        translation_zero, one_apply_eq_self] }
  norm_map' := norm_translation R a

@[simp] theorem translationUnitary_apply (a : Point d) (ξ : space R) :
    translationUnitary R a ξ = translation R a ξ := rfl

theorem translationUnitary_add (a b : Point d) :
    translationUnitary R (a+b) = translationUnitary R a * translationUnitary R b := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [translationUnitary_apply, translation_add]
  rfl

theorem translationUnitary_neg (a : Point d) :
    translationUnitary R (-a) = (translationUnitary R a).symm :=
  LinearIsometryEquiv.ext fun _ => rfl

@[simp] theorem translationUnitary_vacuum (a : Point d) :
    translationUnitary R a (vacuum R) = vacuum R := translation_vacuum R a

end UniqueCFT.GNS
end
