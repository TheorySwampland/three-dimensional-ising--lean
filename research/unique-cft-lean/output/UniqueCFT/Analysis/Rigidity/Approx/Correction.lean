module

public import UniqueCFT.Analysis.Rigidity.Approx.Hensel
import Mathlib.Algebra.Divisibility.Units

/-! A normalized Hensel correction solves an equation with unit
linear part. The correction belongs to the principal ideal generated
by the normalized residual, even if that residual vanishes identically. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Hensel

open MvPowerSeries
open scoped Classical

variable {σ : Type} [Finite σ] {c d w t : MvPowerSeries σ ℂ}
    {g : MvPowerSeries (Option σ) ℂ}

theorem normalized (hc : Conv c) (hz : constantCoeff c = 0) (hg : Conv g) :
    ∃ t : MvPowerSeries σ ℂ, Conv t ∧ constantCoeff t = 0 ∧ c ∣ t ∧
      c + t * (1 + t * subst (assign t) g) = 0 := by
  let f := rename some c + X none * (1 + X none * g)
  have hf : Conv f := (hc.rename some).add
    ((Conv.X none).mul (Conv.one.add ((Conv.X none).mul hg)))
  have h₀ : constantCoeff f = 0 := by simp [f,hz]
  have h₁ : coeff (Finsupp.single none 1) f ≠ 0 := by
    rw [first]
    simp only [f,map_add,pderiv_none_rename,Derivation.leibniz,smul_eq_mul,pderiv_X_self,
      map_mul,constantCoeff_X,zero_mul,map_one,zero_add,add_zero,mul_one]
    exact one_ne_zero
  obtain ⟨t,ht,ht₀,he⟩ := hf.simple_root h₀ h₁
  change subst (assign t) f = 0 at he
  have hs : subst (assign t) (1 : MvPowerSeries (Option σ) ℂ) = 1 := by
    rw [← substAlgHom_apply (has ht₀),map_one]
  unfold f at he
  rw [
    subst_add (has ht₀),rename_apply ht₀,subst_mul (has ht₀),subst_add (has ht₀),
    subst_mul (has ht₀),var_apply ht₀,hs] at he
  refine ⟨t,ht,ht₀,?_,he⟩
  have hu : IsUnit (1 + t * subst (assign t) g) := by
    rw [isUnit_iff_constantCoeff,map_add,map_one,map_mul,ht₀,zero_mul,add_zero]
    exact isUnit_one
  apply hu.dvd_mul_right.mp
  rw [eq_neg_of_add_eq_zero_right he]
  exact dvd_neg.mpr (dvd_refl c)

def adjust (w d : MvPowerSeries σ ℂ) : Option σ → MvPowerSeries (Option σ) ℂ
  | none => rename some w + rename some d * X none
  | some i => X (some i)

theorem adjust_zero (hw : constantCoeff w = 0) (d : MvPowerSeries σ ℂ)
    (i : Option σ) : constantCoeff (adjust w d i) = 0 := by
  cases i <;> simp [adjust,hw]

theorem adjust_apply (hw : constantCoeff w = 0) (d : MvPowerSeries σ ℂ)
    (ht : constantCoeff t = 0) (g : MvPowerSeries (Option σ) ℂ) :
    subst (assign t) (subst (adjust w d) g) = subst (assign (w+d*t)) g := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (adjust_zero hw d)) (has ht)]
  refine congrArg (fun b => subst b g) (funext fun i => ?_)
  cases i
  · rw [adjust,subst_add (has ht),subst_mul (has ht),rename_apply ht,rename_apply ht,
      var_apply ht]
    rfl
  exact subst_X (has ht) _

theorem correction (hc : Conv c) (hz : constantCoeff c = 0)
    (hw : Conv w) (hw₀ : constantCoeff w = 0) (hd : Conv d) (hg : Conv g) :
    ∃ t : MvPowerSeries σ ℂ, Conv t ∧ constantCoeff t = 0 ∧ c ∣ t ∧
      c + t * (1 + t * subst (assign (w+d*t)) g) = 0 := by
  have hb : Conv (subst (adjust w d) g) := by
    refine hg.subst ?_ (adjust_zero hw₀ d)
    rintro (_|i)
    · exact (hw.rename some).add ((hd.rename some).mul (Conv.X none))
    exact Conv.X _
  obtain ⟨t,ht,ht₀,hdv,he⟩ := normalized hc hz hb
  rw [adjust_apply hw₀ d ht₀] at he
  exact ⟨t,ht,ht₀,hdv,he⟩

end UniqueCFT.Rigidity.Approx.Hensel
end
