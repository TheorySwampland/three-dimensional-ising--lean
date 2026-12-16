module

public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import UniqueCFT.Analysis.Rigidity.Approx.Same

/-! A simultaneous substitution in a formal series preserves
congruence modulo any principal ideal in the maximal ideal.
Introduce a single extra variable to carry all the increments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ : Type} [Finite σ] [Finite τ] {a b : σ → MvPowerSeries τ ℂ}
    {h : MvPowerSeries τ ℂ}

theorem split_origin (F : MvPowerSeries (Option τ) ℂ) :
    ∃ G : MvPowerSeries τ ℂ, ∃ Q : MvPowerSeries (Option τ) ℂ,
      F = rename some G + X none * Q := by
  let e := optionEquivLeft τ ℂ
  let G := PowerSeries.constantCoeff (e F)
  have hg : PowerSeries.X ∣ e F - PowerSeries.C G := by
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_eq_zero]
  obtain ⟨q,hq⟩ := hg
  refine ⟨G,e.symm q,?_⟩
  apply e.injective
  rw [map_add,map_mul,AlgEquiv.apply_symm_apply]
  change e F = optionEquivLeft τ ℂ (rename some G) + optionEquivLeft τ ℂ (X none) * q
  rw [optionEquivLeft_rename_some,optionEquivLeft_X_none,← hq,add_sub_cancel]

def sectionAt (h : MvPowerSeries τ ℂ) (i : Option τ) : MvPowerSeries τ ℂ := i.elim h X

omit [Finite τ] in
theorem sectionAt_zero (hh : constantCoeff h = 0) (i : Option τ) :
    constantCoeff (sectionAt h i) = 0 := by
  cases i
  · exact hh
  · exact constantCoeff_X _

theorem along_section (hh : constantCoeff h = 0) (F : MvPowerSeries (Option τ) ℂ) :
    h ∣ subst (sectionAt h) F - subst (sectionAt 0) F := by
  obtain ⟨G,Q,rfl⟩ := split_origin F
  have h₀ := sectionAt_zero (τ := τ) (map_zero constantCoeff)
  have hu := sectionAt_zero hh
  have hu' := hasSubst_of_constantCoeff_zero hu
  have h₀' := hasSubst_of_constantCoeff_zero h₀
  rw [subst_add hu',subst_add h₀',subst_mul hu',subst_mul h₀',
    subst_rename_some hu,subst_rename_some h₀,subst_X hu',subst_X h₀']
  change h ∣ subst X G + h * _ - (subst X G + (0 : MvPowerSeries τ ℂ) * _)
  rw [zero_mul,add_zero,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem subst_dvd (F : MvPowerSeries σ ℂ)
    (hb : ∀ i, constantCoeff (b i) = 0) (hh : constantCoeff h = 0)
    (he : ∀ i, h ∣ a i - b i) : h ∣ subst a F - subst b F := by
  choose q hq using he
  let c (i : σ) : MvPowerSeries (Option τ) ℂ := rename some (b i) + X none * rename some (q i)
  have hc : HasSubst c := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    simp [c,hb]
  have h₀ := sectionAt_zero (τ := τ) (map_zero constantCoeff)
  have hu := sectionAt_zero hh
  have hu' := hasSubst_of_constantCoeff_zero hu
  have h₀' := hasSubst_of_constantCoeff_zero h₀
  have hin (u : MvPowerSeries τ ℂ) (hz : constantCoeff u = 0) (i : σ) :
      subst (sectionAt u) (c i) = b i + u * q i := by
    have hv := sectionAt_zero hz
    have hv' := hasSubst_of_constantCoeff_zero hv
    unfold c
    rw [subst_add hv',subst_mul hv',subst_X hv',
      subst_rename_some hv,subst_rename_some hv]
    change subst X (b i) + u * subst X (q i) = _
    rw [subst_self]
    rfl
  have hm := along_section hh (subst c F)
  rw [subst_comp_subst_apply hc hu',subst_comp_subst_apply hc h₀'] at hm
  have h₁ : (fun i => subst (sectionAt h) (c i)) = a := by
    funext i
    rw [hin _ hh,← hq,add_sub_cancel]
  have h₂ : (fun i => subst (sectionAt (0 : MvPowerSeries τ ℂ)) (c i)) = b := by
    funext i
    rw [hin _ (map_zero constantCoeff),zero_mul,add_zero]
  rwa [h₁,h₂] at hm

end UniqueCFT.Rigidity.Approx
end
