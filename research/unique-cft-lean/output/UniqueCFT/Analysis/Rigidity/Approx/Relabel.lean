module

public import UniqueCFT.Analysis.Rigidity.Approx.Same
public import UniqueCFT.Analysis.Rigidity.Approx.ConvRename

/-! Induction on the number of source coordinates for approximation.
Transport across a bijection is the particular case of substitution
by a section followed by a convergent retraction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Approximation

open MvPowerSeries

variable {δ τ : Type}

theorem empty (τ : Type) [IsEmpty τ] : Approximation τ := by
  intro σ ι _ _ F Z _ hz he N
  refine ⟨Z,?_,hz,he,fun _ => Same.refl _ _⟩
  intro i
  obtain ⟨c,hc⟩ := C_surjective (Z i)
  rw [← hc]
  exact Conv.C _

theorem retract [Finite δ] [Finite τ] (h : Approximation δ)
    (u : δ → MvPowerSeries τ ℂ) (v : τ → MvPowerSeries δ ℂ)
    (hu : ∀ i, Conv (u i)) (hu₀ : ∀ i, constantCoeff (u i) = 0)
    (hv₀ : ∀ i, constantCoeff (v i) = 0) (hr : ∀ i, subst u (v i) = X i) :
    Approximation τ := by
  intro σ ι _ _ F Z hf hz he N
  have hU := hasSubst_of_constantCoeff_zero hu₀
  have hV := hasSubst_of_constantCoeff_zero hv₀
  let W (i : σ) := subst v (Z i)
  have hw : ∀ i, constantCoeff (W i) = 0 :=
    fun i => constantCoeff_subst_eq_zero hV hv₀ (hz i)
  have hw' (i : ι) : subst W (F i) = 0 := by
    unfold W
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz) hV,
      he,← substAlgHom_apply hV,map_zero]
  obtain ⟨Y,hy,hy₀,hy',hs⟩ := h F W hf hw hw' N
  refine ⟨fun i => subst u (Y i),fun i => (hy i).subst hu hu₀,
    fun i => constantCoeff_subst_eq_zero hU hu₀ (hy₀ i),?_,?_⟩
  · intro j
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hy₀) hU,
      hy',← substAlgHom_apply hU,map_zero]
  intro i
  have ht := (hs i).subst_right hu₀
  unfold W at ht
  rw [subst_comp_subst_apply hV hU,funext hr,subst_self] at ht
  exact ht

theorem equiv [Finite δ] (e : δ ≃ τ) (h : Approximation δ) : Approximation τ := by
  let := Finite.of_equiv δ e
  intro ρ ι _ _ F Z
  exact h.retract (fun i => X (e i)) (fun i => X (e.symm i))
    (fun _ => Conv.X _) (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _)
    (fun i => (subst_X (HasSubst.X_comp e) (e.symm i)).trans
      (congrArg X (e.apply_symm_apply i))) F Z

theorem of_option (step : ∀ (σ : Type) [Finite σ], Approximation σ → Approximation (Option σ))
    (τ : Type) [Finite τ] : Approximation τ := by
  have result : ∀ [Finite τ], Approximation τ := by
    refine Finite.induction_empty_option (P := fun U => ∀ [Finite U], Approximation U)
      ?_ ?_ ?_ τ
    · intro A B e h _
      let := Finite.of_equiv B e.symm
      intro ρ ι _ _ F Z
      exact equiv e (@h _) F Z
    · intro _ ρ ι _ _ F Z
      exact empty _ F Z
    intro A _ h _ ρ ι _ _ F Z
    exact step A (@h _) F Z
  intro ρ ι _ _ F Z
  exact result F Z

end UniqueCFT.Rigidity.Approx.Approximation
end
