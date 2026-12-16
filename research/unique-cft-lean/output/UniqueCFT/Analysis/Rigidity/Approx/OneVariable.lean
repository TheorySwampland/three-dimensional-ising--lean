module

public import UniqueCFT.Analysis.Rigidity.Approx.Preparation
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Polynomial evaluation in the last variable, indexed by none.
Adjoining that variable, substituting arbitrary centered coordinates,
and differentiating agree with their formal series counterparts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries
open scoped Classical

variable {σ τ : Type} {z : Option σ → MvPowerSeries τ ℂ}

theorem pderiv_none_fromPoly (p : Polynomial (MvPowerSeries σ ℂ)) :
    pderiv none (fromPoly p) = fromPoly p.derivative := by
  ext i
  rw [coeff_pderiv,fromPoly_coeff,fromPoly_coeff,Finsupp.some_add,
    Finsupp.some_single_none,add_zero,Finsupp.add_apply,Finsupp.single_eq_same,
    Polynomial.coeff_derivative]
  rw [← map_natCast (C (σ := σ) (R := ℂ)) (i none),← map_one (C (σ := σ) (R := ℂ)),
    ← map_add,coeff_mul_C]

variable [Finite σ]

theorem optionEquivLeft_rename_some (a : MvPowerSeries σ ℂ) :
    optionEquivLeft σ ℂ (rename some a) = PowerSeries.C a := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C]
  ext d
  rw [coeff_coeff_optionEquivLeft]
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    have he : d.optionElim 0 = d.embDomain .some := by
      ext i
      cases i <;> simp
    rw [he]
    exact coeff_embDomain_rename .some a d
  rw [ite_eq_right hn,map_zero]
  apply coeff_rename_eq_zero
  rintro ⟨u,hu⟩
  have he := congrArg (fun t : Option σ →₀ ℕ => t none) hu
  simp only [Finsupp.mapDomain_of_notMem_range u none (by simp : none ∉ Set.range (some : σ → Option σ)),
    Finsupp.optionElim_apply_none] at he
  exact hn he.symm

theorem fromPoly_C (a : MvPowerSeries σ ℂ) : fromPoly (Polynomial.C a) = rename some a := by
  apply (optionEquivLeft σ ℂ).injective
  rw [fromPoly,AlgEquiv.apply_symm_apply,Polynomial.coe_C,optionEquivLeft_rename_some]

theorem fromPoly_eq_eval₂ (p : Polynomial (MvPowerSeries σ ℂ)) :
    fromPoly p = p.eval₂ (rename some).toRingHom (X none) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add,← hp,← hq,fromPoly,Polynomial.coe_add,map_add]
    rfl
  | monomial n a =>
    apply (optionEquivLeft σ ℂ).injective
    rw [fromPoly,AlgEquiv.apply_symm_apply,Polynomial.coe_monomial,
      Polynomial.eval₂_monomial,map_mul,map_pow,optionEquivLeft_X_none]
    exact (PowerSeries.monomial_eq_C_mul_X_pow _ _).trans
      (congrArg (· * PowerSeries.X^n) (optionEquivLeft_rename_some a).symm)

theorem subst_rename_some (hz : ∀ i, constantCoeff (z i) = 0) (a : MvPowerSeries σ ℂ) :
    subst z (rename some a) = subst (fun i => z (some i)) a := by
  rw [rename_eq_subst,subst_comp_subst_apply (HasSubst.X_comp _)
    (hasSubst_of_constantCoeff_zero hz)]
  simp only [Function.comp_apply,subst_X (hasSubst_of_constantCoeff_zero hz)]

theorem fromPoly_subst (p : Polynomial (MvPowerSeries σ ℂ))
    (hz : ∀ i, constantCoeff (z i) = 0) :
    subst z (fromPoly p) =
      p.eval₂ (substAlgHom (R := ℂ)
        (hasSubst_of_constantCoeff_zero (fun i => hz (some i)))).toRingHom (z none) := by
  let φ := (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero hz)).toRingHom
  have he : φ.comp (rename some).toRingHom =
      (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero (fun i => hz (some i)))).toRingHom :=
    RingHom.ext fun a => by
      change substAlgHom (hasSubst_of_constantCoeff_zero hz) (rename some a) =
        substAlgHom (hasSubst_of_constantCoeff_zero (fun i => hz (some i))) a
      rw [substAlgHom_apply,substAlgHom_apply,subst_rename_some hz]
  have hx : φ (X none) = z none := substAlgHom_X (hasSubst_of_constantCoeff_zero hz) _
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hz)]
  change φ (fromPoly p) = _
  rw [fromPoly_eq_eval₂,Polynomial.hom_eval₂,he,hx]

end UniqueCFT.Rigidity.Approx
end
