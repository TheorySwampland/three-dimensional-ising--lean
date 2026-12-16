module

public import UniqueCFT.Analysis.Rigidity.Approx.Hensel

/-! Two divisions by the difference between the final variable
and a centered convergent section. The first remainder is the value
on the section and the second is its partial derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Hensel

open MvPowerSeries
open scoped Classical

variable {σ : Type} [Finite σ] {f : MvPowerSeries (Option σ) ℂ}
    {w d : MvPowerSeries σ ℂ}

def linear (w : MvPowerSeries σ ℂ) : MvPowerSeries (Option σ) ℂ :=
  X none - rename some w

theorem linear_constant (hw : constantCoeff w = 0) :
    constantCoeff (linear w) = 0 := by
  rw [linear,map_sub,constantCoeff_X,constantCoeff_rename,hw,sub_zero]

theorem linear_derivative (w : MvPowerSeries σ ℂ) :
    pderiv none (linear w) = 1 := by
  rw [linear,map_sub,pderiv_X_self,pderiv_none_rename,sub_zero]

theorem linear_apply {y : MvPowerSeries σ ℂ} (hy : constantCoeff y = 0)
    (w : MvPowerSeries σ ℂ) : subst (assign y) (linear w) = y-w := by
  rw [linear,subst_sub (has hy),var_apply hy,rename_apply hy]

theorem split_at (hf : Conv f) (hw : Conv w) (h₀ : constantCoeff w = 0) :
    ∃ q : MvPowerSeries (Option σ) ℂ, Conv q ∧
      f = q * linear w + rename some (subst (assign w) f) := by
  have h₁ : coeff (Finsupp.single none 1) (linear w) ≠ 0 := by
    rw [first,linear_derivative,map_one]
    exact one_ne_zero
  have hc : Conv (linear w) := (Conv.X none).sub (hw.rename some)
  obtain ⟨q,z,hq,_,he⟩ := hf.divide_one hc (linear_constant h₀) h₁
  have hz : subst (assign w) f = z := by
    rw [he,subst_add (has h₀),subst_mul (has h₀),linear_apply h₀,
      sub_self,mul_zero,zero_add,rename_apply h₀]
  exact ⟨q,hq,he.trans (by rw [hz])⟩

theorem expansion_eq (hf : Conv f) (hw : Conv w) (h₀ : constantCoeff w = 0)
    (hd : subst (assign w) (pderiv none f) = d) :
    ∃ g : MvPowerSeries (Option σ) ℂ, Conv g ∧
    f = (g * linear w + rename some d) * linear w + rename some (subst (assign w) f) := by
  obtain ⟨q,hq,he⟩ := split_at hf hw h₀
  obtain ⟨g,hg,hq'⟩ := split_at hq hw h₀
  have hd' : subst (assign w) q = d := by
    rw [he,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,linear_derivative,
      pderiv_none_rename,add_zero,mul_one,subst_add (has h₀),subst_mul (has h₀),
      linear_apply h₀,sub_self,zero_mul,add_zero] at hd
    exact hd
  rw [hd'] at hq'
  exact ⟨g,hg,he.trans (by rw [hq'])⟩

theorem expansion (hf : Conv f) (hw : Conv w) (h₀ : constantCoeff w = 0)
    (hd : subst (assign w) (pderiv none f) = d) :
    ∃ g : MvPowerSeries (Option σ) ℂ, Conv g ∧
    ∀ y : MvPowerSeries σ ℂ, constantCoeff y = 0 →
      subst (assign y) f =
        (subst (assign y) g * (y-w) + d) * (y-w) + subst (assign w) f := by
  obtain ⟨g,hg,he⟩ := expansion_eq hf hw h₀ hd
  refine ⟨g,hg,fun y hy => ?_⟩
  refine (congrArg (subst (assign y)) he).trans ?_
  rw [subst_add (has hy),subst_mul (has hy),subst_add (has hy),subst_mul (has hy),
    linear_apply hy,rename_apply hy,rename_apply hy]

end UniqueCFT.Rigidity.Approx.Hensel
end
