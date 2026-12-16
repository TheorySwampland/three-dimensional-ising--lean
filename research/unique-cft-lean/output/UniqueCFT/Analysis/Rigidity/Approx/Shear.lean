module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! A triangular change of formal variables fixes the distinguished
axis parameter and adds a positive power of it to each other variable.
Subtracting the same powers gives the inverse. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} (m : σ → ℕ)

def shift : Option σ → MvPowerSeries (Option σ) ℂ
  | none => X none
  | some i => X (some i) + X none ^ (m i + 1)

def unshift : Option σ → MvPowerSeries (Option σ) ℂ
  | none => X none
  | some i => X (some i) - X none ^ (m i + 1)

theorem shift_constant (i : Option σ) : constantCoeff (shift m i) = 0 := by
  cases i <;> simp [shift]

theorem unshift_constant (i : Option σ) : constantCoeff (unshift m i) = 0 := by
  cases i <;> simp [unshift]

variable [Finite σ]

theorem shift_has : HasSubst (shift m) := hasSubst_of_constantCoeff_zero (shift_constant m)
theorem unshift_has : HasSubst (unshift m) := hasSubst_of_constantCoeff_zero (unshift_constant m)

private theorem shift_after_unshift :
    (fun i => subst (shift m) (unshift m i)) = X := by
  funext i
  cases i
  · exact subst_X (shift_has m) _
  rw [unshift,subst_sub (shift_has m),subst_X (shift_has m),
    subst_pow (shift_has m),subst_X (shift_has m),shift,shift,add_sub_cancel_right]

private theorem unshift_after_shift :
    (fun i => subst (unshift m) (shift m i)) = X := by
  funext i
  cases i
  · exact subst_X (unshift_has m) _
  rw [shift,subst_add (unshift_has m),subst_X (unshift_has m),
    subst_pow (unshift_has m),subst_X (unshift_has m),unshift,unshift,sub_add_cancel]

def shear : MvPowerSeries (Option σ) ℂ ≃ₐ[ℂ] MvPowerSeries (Option σ) ℂ :=
  AlgEquiv.ofAlgHom (substAlgHom (shift_has m)) (substAlgHom (unshift_has m))
    (by
      apply AlgHom.ext
      intro f
      rw [AlgHom.comp_apply,substAlgHom_apply,substAlgHom_apply,
        subst_comp_subst_apply (unshift_has m) (shift_has m),shift_after_unshift,subst_self]
      rfl)
    (by
      apply AlgHom.ext
      intro f
      rw [AlgHom.comp_apply,substAlgHom_apply,substAlgHom_apply,
        subst_comp_subst_apply (shift_has m) (unshift_has m),unshift_after_shift,subst_self]
      rfl)

theorem shear_apply (f : MvPowerSeries (Option σ) ℂ) :
    shear m f = subst (shift m) f := substAlgHom_apply (shift_has m) f

theorem unshear_apply (f : MvPowerSeries (Option σ) ℂ) :
    (shear m).symm f = subst (unshift m) f := substAlgHom_apply (unshift_has m) f

theorem shear_X (i : Option σ) : shear m (X i) = shift m i := by
  rw [shear_apply,subst_X (shift_has m)]

theorem unshear_X (i : Option σ) : (shear m).symm (X i) = unshift m i := by
  rw [unshear_apply,subst_X (unshift_has m)]

end UniqueCFT.Rigidity.Approx
end
