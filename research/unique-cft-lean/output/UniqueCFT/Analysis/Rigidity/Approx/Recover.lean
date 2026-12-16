module

public import UniqueCFT.Analysis.Rigidity.Approx.Resolve
public import UniqueCFT.Analysis.Rigidity.Approx.Same

/-! Return to the original equations. One nonzero coefficient of
the clearing factor determines the extra precision needed at the
triangular solution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {τ : Type} [Finite τ]

theorem approximation_of_triangular
    (h : ∀ {δ : Type} [Finite δ] {n : ℕ} (g : Fin n → MvPowerSeries δ ℂ)
      (j : Fin n ↪ δ) (w : δ → MvPowerSeries τ ℂ), Triangular g j w → ∀ N : ℕ,
      ∃ w' : δ → MvPowerSeries τ ℂ, (∀ i, Conv (w' i)) ∧
        (∀ i, constantCoeff (w' i) = 0) ∧ (∀ i, subst w' (g i) = 0) ∧
        ∀ i, Same N (w' i) (w i)) :
    Approximation τ := by
  intro σ ι _ _ F Z hf hz hr N
  obtain ⟨D⟩ := resolve F Z hf hz hr
  obtain ⟨d,hd⟩ := not_forall.mp (mt eq_zero_iff_forall_coeff_zero.mpr D.ne)
  obtain ⟨w,hw,hw₀,hwg,he⟩ := h D.g D.j D.W D.triangle (max N (d.degree+1))
  have hn := (Same.subst D.s hw₀ D.triangle.centered he).ne
    ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hd
  refine ⟨fun i => subst w (D.A i),fun i => (D.conv i).subst hw hw₀,
    fun i => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hw₀)
      hw₀ (D.centered i),D.sound w hw₀ hn hwg,?_⟩
  intro i
  rw [← D.lift i]
  exact (Same.subst (D.A i) hw₀ D.triangle.centered he).mono (le_max_left _ _)

end UniqueCFT.Rigidity.Approx
end
