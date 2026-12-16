module

public import UniqueCFT.Analysis.Rigidity.Approx.Expansion

/-! Separate one coordinate in the source, divide twice, and then
specialize all the other coefficients. No regularity is required
for the derivative along the given section. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Hensel

open MvPowerSeries
open scoped Classical

variable {δ τ : Type} [Finite δ] [Finite τ]
    {f : MvPowerSeries δ ℂ} {w : δ → MvPowerSeries τ ℂ}

def separate (j : δ) : δ ↪ Option δ where
  toFun i := if i = j then none else some i
  inj' := by
    intro i k h
    dsimp only at h
    by_cases hi : i = j <;> by_cases hk : k = j <;> simp_all

omit [Finite δ] in
theorem separate_self (j : δ) : separate j j = none := ite_eq_left rfl

omit [Finite δ] in
theorem separate_ne {j i : δ} (hi : i ≠ j) : separate j i = some i := ite_eq_right hi

omit [Finite τ] in
theorem subst_separate {z : Option δ → MvPowerSeries τ ℂ}
    (hz : ∀ i, constantCoeff (z i) = 0) (j : δ) (f : MvPowerSeries δ ℂ) :
    subst z (rename (separate j) f) = subst (fun i => z (separate j i)) f := by
  rw [rename_eq_subst,subst_comp_subst_apply (HasSubst.X_comp _)
    (hasSubst_of_constantCoeff_zero hz)]
  simp only [Function.comp_apply,subst_X (hasSubst_of_constantCoeff_zero hz)]

theorem recover (j : δ) (f : MvPowerSeries δ ℂ) :
    subst (assign (X j)) (rename (separate j) f) = f := by
  rw [subst_separate (centered (constantCoeff_X _))]
  have he : (fun i => assign (X j : MvPowerSeries δ ℂ) (separate j i)) = X := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [separate_self]
      rfl
    rw [separate_ne hi]
    rfl
  rw [he,subst_self]
  rfl

theorem coordinate_expansion (hf : Conv f) (j : δ) :
    ∃ g : MvPowerSeries (Option δ) ℂ, Conv g ∧
      rename (separate j) f =
      (g * linear (X j) + rename some (pderiv j f)) * linear (X j) + rename some f := by
  have hd : subst (assign (X j)) (pderiv none (rename (separate j) f)) = pderiv j f := by
    have hd := pderiv_rename_embedding (separate j) j f
    rw [separate_self] at hd
    rw [hd,recover]
  obtain ⟨g,hg,he⟩ := expansion_eq (hf.rename (separate j)) (Conv.X j)
    (constantCoeff_X _) hd
  rw [recover] at he
  exact ⟨g,hg,he⟩

def valueAt (w : δ → MvPowerSeries τ ℂ) (y : MvPowerSeries τ ℂ) (i : Option δ) :=
  i.elim y w

def parameters (w : δ → MvPowerSeries τ ℂ) (i : Option δ) : MvPowerSeries (Option τ) ℂ :=
  i.elim (X none) (fun k => rename some (w k))

omit [Finite δ] in
theorem parameters_zero (hw : ∀ i, constantCoeff (w i) = 0) (i : Option δ) :
    constantCoeff (parameters w i) = 0 := by cases i <;> simp [parameters,hw]

omit [Finite δ] in
theorem parameters_conv (hw : ∀ i, Conv (w i)) (i : Option δ) :
    Conv (parameters w i) := by
  cases i
  · exact Conv.X _
  exact (hw _).rename some

theorem parameters_apply (hw : ∀ i, constantCoeff (w i) = 0)
    {y : MvPowerSeries τ ℂ} (hy : constantCoeff y = 0) (g : MvPowerSeries (Option δ) ℂ) :
    subst (assign y) (subst (parameters w) g) = subst (valueAt w y) g := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (parameters_zero hw)) (has hy)]
  refine congrArg (fun a => subst a g) (funext fun i => ?_)
  cases i
  · exact var_apply hy
  exact rename_apply hy _

theorem update_expansion [DecidableEq δ] (hf : Conv f) (j : δ)
    (hw : ∀ i, Conv (w i)) (h₀ : ∀ i, constantCoeff (w i) = 0) :
    ∃ g : MvPowerSeries (Option τ) ℂ, Conv g ∧
    ∀ y : MvPowerSeries τ ℂ, constantCoeff y = 0 →
      subst (Function.update w j y) f =
        (subst (assign y) g * (y-w j) + subst w (pderiv j f)) * (y-w j) + subst w f := by
  obtain ⟨g,hg,he⟩ := coordinate_expansion hf j
  refine ⟨subst (parameters w) g,hg.subst (parameters_conv hw) (parameters_zero h₀),?_⟩
  intro y hy
  have hv : ∀ i, constantCoeff (valueAt w y i) = 0 := by
    rintro (_|i)
    · exact hy
    exact h₀ i
  have he' : (fun i => valueAt w y (separate j i)) = Function.update w j y := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [separate_self,Function.update_self]
      rfl
    rw [separate_ne hi,Function.update_of_ne hi]
    rfl
  have ha := hasSubst_of_constantCoeff_zero hv
  have hl : subst (valueAt w y) (linear (X j)) = y-w j := by
    rw [linear,subst_sub ha,subst_X ha,subst_rename_some hv]
    change y - subst w (X j : MvPowerSeries δ ℂ) = _
    rw [subst_X (hasSubst_of_constantCoeff_zero h₀)]
  rw [← he',← subst_separate hv,he,subst_add ha,subst_mul ha,subst_add ha,
    subst_mul ha,hl,subst_rename_some hv,subst_rename_some hv,parameters_apply h₀ hy]
  rfl

end UniqueCFT.Rigidity.Approx.Hensel
end
