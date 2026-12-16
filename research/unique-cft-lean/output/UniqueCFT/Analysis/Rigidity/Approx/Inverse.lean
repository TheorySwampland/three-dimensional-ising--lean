module

public import UniqueCFT.Analysis.Rigidity.Approx.PicardBound

/-! Convergent inverse coordinates at the identity tangent. The
nonlinear part is solved as a formal fixed point and its coefficients
are bounded on a common polydisc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} [Finite σ] {T : σ → MvPowerSeries σ ℂ}

theorem inverse_of_jet (hT : ∀ i, Conv (T i))
    (h : ∀ i d, Finsupp.degree d < 2 → coeff d (T i) = coeff d (X i)) :
    ∃ U : σ → MvPowerSeries σ ℂ, (∀ i, Conv (U i)) ∧ (∀ i, constantCoeff (U i) = 0) ∧
      ∀ i, subst U (T i) = X i := by
  let F (i : σ) := X i - T i
  have hf (i : σ) (d : σ →₀ ℕ) (hd : Finsupp.degree d < 2) : coeff d (F i) = 0 := by
    rw [show F i = X i-T i from rfl,map_sub,h i d hd,sub_self]
  have hx (i : σ) : constantCoeff (X i : MvPowerSeries σ ℂ) = 0 := constantCoeff_X i
  let U := Picard.solution X F
  have hu (i : σ) : constantCoeff (U i) = 0 := Picard.solution_zero hx hf i
  refine ⟨U,Picard.solution_conv hx hf Conv.X (fun i => (Conv.X i).sub (hT i)),hu,?_⟩
  intro i
  have he : U i = X i + subst U (F i) := Picard.solution_eq hx hf i
  have hs := hasSubst_of_constantCoeff_zero hu
  rw [show F i = X i-T i from rfl,subst_sub hs,subst_X hs,← add_sub_assoc] at he
  have hv := sub_eq_iff_eq_add.mp he.symm
  rw [add_comm (X i)] at hv
  exact (add_left_cancel hv).symm

theorem inverse_exists (hT : ∀ i, Conv (T i)) (h₀ : ∀ i, constantCoeff (T i) = 0)
    (h₁ : ∀ i j, coeff (Finsupp.single j 1) (T i) = coeff (Finsupp.single j 1) (X i)) :
    ∃ U : σ → MvPowerSeries σ ℂ, (∀ i, Conv (U i)) ∧ (∀ i, constantCoeff (U i) = 0) ∧
      ∀ i, subst U (T i) = X i := by
  apply inverse_of_jet hT
  intro i d hd
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with hd|hd
  · rw [(Finsupp.degree_eq_zero_iff _).mp hd,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,h₀,constantCoeff_X]
  have hu : d ∈ Set.range (fun j : σ => Finsupp.single j 1) := by
    rw [Finsupp.range_single_one]
    exact hd
  obtain ⟨j,rfl⟩ := hu
  exact h₁ i j

end UniqueCFT.Rigidity.Approx
end
