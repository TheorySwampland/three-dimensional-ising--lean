module

public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import UniqueCFT.Analysis.Rigidity.Approx.DerivativeRename
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename

/-! Evaluation in a centered series for the final variable.
Dividing that variable by an equation with zero constant term
gives a unit quotient as soon as the remainder omits this variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Hensel

open MvPowerSeries
open scoped Classical

variable {σ : Type} {w : MvPowerSeries σ ℂ} {f q : MvPowerSeries (Option σ) ℂ}

def assign (w : MvPowerSeries σ ℂ) (i : Option σ) := i.elim w X

theorem centered (hw : constantCoeff w = 0) (i : Option σ) :
    constantCoeff (assign w i) = 0 := by
  cases i
  · exact hw
  exact constantCoeff_X _

theorem first (f : MvPowerSeries (Option σ) ℂ) :
    coeff (Finsupp.single none 1) f = constantCoeff (pderiv none f) := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv,zero_add,Finsupp.zero_apply,
    Nat.cast_zero,zero_add,mul_one]

variable [Finite σ]

theorem has (hw : constantCoeff w = 0) : HasSubst (assign w) :=
  hasSubst_of_constantCoeff_zero (centered hw)

theorem rename_apply (hw : constantCoeff w = 0) (b : MvPowerSeries σ ℂ) :
    subst (assign w) (rename some b) = b := by
  rw [subst_rename_some (centered hw)]
  exact congrFun subst_self b

theorem var_apply (hw : constantCoeff w = 0) :
    subst (assign w) (X none : MvPowerSeries (Option σ) ℂ) = w := subst_X (has hw) _

theorem conv_apply (hf : Conv f) (hv : Conv w) (hw : constantCoeff w = 0) :
    Conv (subst (assign w) f) := by
  refine hf.subst ?_ (centered hw)
  intro i
  cases i
  · exact hv
  exact Conv.X _

theorem quotient_unit (hf : constantCoeff f = 0)
    (h : X none = q * f + rename some w) : IsUnit q := by
  have hd := congrArg (pderiv none) h
  rw [pderiv_X_self,map_add,Derivation.leibniz,pderiv_none_rename,add_zero,
    smul_eq_mul,smul_eq_mul] at hd
  have he := congrArg constantCoeff hd
  rw [map_one,map_add,map_mul,map_mul,hf,zero_mul,add_zero] at he
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  exact left_ne_zero_of_mul (ne_zero_of_eq_one he.symm)

theorem root_from_division (hf : constantCoeff f = 0)
    (h : X none = q * f + rename some w) :
    constantCoeff w = 0 ∧ subst (assign w) f = 0 := by
  have hw := congrArg constantCoeff h
  rw [constantCoeff_X,map_add,map_mul,hf,mul_zero,zero_add,constantCoeff_rename] at hw
  have hq : IsUnit (subst (assign w) q) := by
    rw [← substAlgHom_apply (has hw.symm)]
    exact (quotient_unit hf h).map _
  have he := congrArg (subst (assign w)) h
  rw [var_apply hw.symm,subst_add (has hw.symm),subst_mul (has hw.symm),
    rename_apply hw.symm] at he
  refine ⟨hw.symm,hq.mul_left_cancel ?_⟩
  rw [mul_zero]
  exact add_right_cancel (he.symm.trans (zero_add w).symm)

end UniqueCFT.Rigidity.Approx.Hensel
end
