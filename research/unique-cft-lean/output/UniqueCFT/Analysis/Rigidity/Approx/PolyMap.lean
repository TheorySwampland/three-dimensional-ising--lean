module

public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import UniqueCFT.Analysis.Rigidity.Approx.Subst

/-! A centered substitution on the coefficient ring extends by
fixing the distinguished variable. This sends any polynomial in
that variable to its image under the coefficient homomorphism. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open MvPowerSeries

variable {σ κ : Type} {z : κ → MvPowerSeries σ ℂ}

variable [Finite σ]

def extend (z : κ → MvPowerSeries σ ℂ) : Option κ → MvPowerSeries (Option σ) ℂ
  | none => X none
  | some i => rename some (z i)

theorem extend_centered (hz : ∀ i, constantCoeff (z i) = 0) :
    ∀ i, constantCoeff (extend z i) = 0 := by
  rintro (_|i)
  · exact constantCoeff_X none
  exact (constantCoeff_rename some (z i)).trans (hz i)

variable [Finite κ]

def coeffMap (hz : ∀ i, constantCoeff (z i) = 0) :
    MvPowerSeries κ ℂ →+* MvPowerSeries σ ℂ :=
  (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero hz)).toRingHom

omit [Finite σ] in
theorem coeffMap_apply (hz : ∀ i, constantCoeff (z i) = 0) (q : MvPowerSeries κ ℂ) :
    coeffMap hz q = subst z q := substAlgHom_apply _ _

theorem extended_fromPoly (hz : ∀ i, constantCoeff (z i) = 0)
    (p : Polynomial (MvPowerSeries κ ℂ)) :
    subst (extend z) (fromPoly p) = fromPoly (p.map (coeffMap hz)) := by
  have hh := extend_centered hz
  have he : (substAlgHom (R := ℂ)
      (hasSubst_of_constantCoeff_zero (fun i => hh (some i)))).toRingHom =
      (rename some).toRingHom.comp (coeffMap hz) := by
    apply RingHom.ext
    intro q
    change substAlgHom (R := ℂ) _ q = rename some (coeffMap hz q)
    rw [substAlgHom_apply,coeffMap_apply,rename_eq_subst,subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero hz) (HasSubst.X_comp _)]
    simp only [extend,rename_eq_subst]
  rw [fromPoly_subst p hh,fromPoly_eq_eval₂,Polynomial.eval₂_map,he]
  rfl

theorem extended_power (hz : ∀ i, constantCoeff (z i) = 0)
    (p : Polynomial (MvPowerSeries κ ℂ)) (L : ℕ) :
    subst (extend z) ((fromPoly p)^L) = (fromPoly (p.map (coeffMap hz)))^L := by
  rw [subst_pow (hasSubst_of_constantCoeff_zero (extend_centered hz)),extended_fromPoly hz]

end UniqueCFT.Rigidity.Approx.Universal
end
