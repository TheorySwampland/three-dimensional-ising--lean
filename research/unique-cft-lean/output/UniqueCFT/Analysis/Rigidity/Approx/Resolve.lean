module

public import UniqueCFT.Analysis.Rigidity.Approx.Coordinates
public import UniqueCFT.Analysis.Rigidity.Approx.Extend
public import UniqueCFT.Analysis.Rigidity.Approx.Polynomial
public import UniqueCFT.Analysis.Rigidity.Approx.Regular
public import UniqueCFT.Analysis.Rigidity.Approx.ConvPrepare
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Choose

/-! Regularization by induction on the number of target coordinates.
Retain the distinguished factor alongside the remainders. This ensures
that solutions of the triangular system satisfy the equation used as
divisor as well as all the equations that were divided by it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ ι : Type} [Finite σ] [Finite ι]

theorem Resolvable.regular (h : Resolvable σ τ)
    (F : ι → MvPowerSeries (Option σ) ℂ) (Z : Option σ → MvPowerSeries τ ℂ)
    (hf : ∀ i, Conv (F i)) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hr : ∀ i, subst Z (F i) = 0) {n : ℕ} {i₀ : ι}
    (hc : coeff (Finsupp.single none n) (F i₀) ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) (F i₀) = 0) :
    Nonempty (Resolution F Z) := by
  obtain ⟨a,u,hu,he,hm,ha⟩ := (hf i₀).preparation hc hl
  have hZ := hasSubst_of_constantCoeff_zero hz
  have h₀ : subst Z (fromPoly a) = 0 := by
    have ht := hr i₀
    rw [he,subst_mul hZ] at ht
    apply (mul_eq_zero.mp ht).resolve_left
    rw [← substAlgHom_apply hZ]
    exact (hu.map (substAlgHom hZ)).ne_zero
  choose q r hq hR hdiv hdeg using fun i => (hf i).division_poly (hf i₀) hc hl
  let f : Option ι → Polynomial (MvPowerSeries σ ℂ) := fun i => i.elim a r
  have hconv : ∀ i j, Conv ((f i).coeff j) := by
    rintro (_|i)
    · exact ha
    exact hR i
  have hroot : ∀ i, subst Z (fromPoly (f i)) = 0 := by
    rintro (_|i)
    · exact h₀
    have hv := hr i
    rw [hdiv i,subst_add hZ,subst_mul hZ,hr,mul_zero,zero_add] at hv
    exact hv
  obtain ⟨p,s,J,hJ,b,hp,hs,hb,hp₀,hd,hs₀,hb₀,hlift⟩ :=
    descend_poly hz ⟨a,hm,ha,h₀⟩ f hconv hroot
  obtain ⟨D⟩ := h b (fun i => Z (some i)) hb (fun i => hz (some i)) hb₀
  apply D.extend hz hp hs hp₀ hd hs₀
  intro y hy hsy hpy hby i
  have ht := hlift y hy hsy hpy hby
  have hY := hasSubst_of_constantCoeff_zero hy
  have hg : subst y (F i₀) = 0 := by
    rw [he,subst_mul hY,show subst y (fromPoly a) = 0 from ht none,mul_zero]
  rw [hdiv i,subst_add hY,subst_mul hY,hg,mul_zero,zero_add]
  exact ht (some i)

theorem Resolvable.option (h : Resolvable σ τ) : Resolvable (Option σ) τ := by
  intro κ _ F Z hf hz hr
  by_cases h₀ : ∀ i, F i = 0
  · exact Resolution.empty hz h₀
  obtain ⟨i,hi⟩ := not_forall.mp h₀
  obtain ⟨m,n,hc,hl⟩ := exists_regular hi
  let F' := fun j => shear m (F j)
  let Y := fun j => subst Z (unshift m j)
  have hZ := hasSubst_of_constantCoeff_zero hz
  have hy : ∀ j, constantCoeff (Y j) = 0 :=
    fun j => constantCoeff_subst_eq_zero hZ hz (unshift_constant m j)
  have hr' (j : κ) : subst Y (F' j) = 0 := by
    unfold Y F'
    rw [← subst_comp_subst_apply (unshift_has m) hZ,← unshear_apply,
      AlgEquiv.symm_apply_apply,hr]
  obtain ⟨D⟩ := h.regular F' Y (fun j => (hf j).shear m) hy hr' (i₀ := i) hc hl
  exact Resolution.unshear m hz D

theorem resolve (F : ι → MvPowerSeries σ ℂ) (Z : σ → MvPowerSeries τ ℂ)
    (hf : ∀ i, Conv (F i)) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hr : ∀ i, subst Z (F i) = 0) : Nonempty (Resolution F Z) := by
  have h : ∀ [Finite σ], Resolvable σ τ := by
    refine Finite.induction_empty_option (P := fun U => ∀ [Finite U], Resolvable U τ)
      ?_ ?_ ?_ σ
    · intro A B e h _
      let hA : Finite A := Finite.of_equiv B e.symm
      exact @Resolvable.equiv B τ A hA e (@h hA)
    · intro
      exact @Resolvable.empty PEmpty τ inferInstance
    intro A _ h _
    exact @Resolvable.option A τ inferInstance (@h inferInstance)
  exact h F Z hf hz hr

end UniqueCFT.Rigidity.Approx
end
