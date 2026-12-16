module

public import UniqueCFT.Analysis.Rigidity.Approx.Diagonal
public import UniqueCFT.Analysis.Rigidity.Approx.DivisibleApproximation

/-! The induction step for a triangular system. First use a finite
system in one fewer source variables to preserve only divisibilities.
Correct in the full source, then undo the original shear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ δ : Type} [Finite σ] [Finite δ] {n : ℕ}
    {g : Fin n → MvPowerSeries δ ℂ} {j : Fin n ↪ δ}
    {w : δ → MvPowerSeries (Option σ) ℂ}

theorem Triangular.lift (ht : Triangular g j w) (ih : Approximation σ) (N : ℕ) :
    ∃ w' : δ → MvPowerSeries (Option σ) ℂ, (∀ i, Conv (w' i)) ∧
      (∀ i, constantCoeff (w' i) = 0) ∧ (∀ i, subst w' (g i) = 0) ∧
      ∀ i, Same N (w' i) (w i) := by
  obtain ⟨m,A,hA,hpos,hassoc⟩ := ht.distinguished
  let W (i : δ) := shear m (w i)
  have hW (i : δ) : constantCoeff (W i) = 0 := by
    unfold W
    rw [shear_apply]
    exact constantCoeff_subst_eq_zero (shift_has m) (shift_constant m) (ht.centered i)
  have hr (i : Fin n) : subst W (g i) = 0 := by
    unfold W
    rw [← shear_subst m ht.centered,ht.root,map_zero]
  obtain ⟨a,p,_,hne,hp,ha,hz,_,he,hdiv,hδ⟩ :=
    divisible_approximation ih hA hpos hW ht.conv (conv_diagonal ht.conv) hr hassoc N (N+2+2*n)
  have hb : Ready g j a p 0 (N+2+2*n) := by
    refine ⟨hp,hz,fun i hi => (Nat.not_lt_zero _ hi).elim,hdiv,?_⟩
    intro i
    exact (diagonal_dvd hz i).trans ((dvd_mul_left _ (X none)).trans hδ.dvd)
  obtain ⟨q,hq,hq₀,hs,hc⟩ := hb.finish ha hne ht.conv ht.upper
  refine ⟨fun i => (shear m).symm (q i),fun i => (hq i).unshear m,?_,?_,?_⟩
  · intro i
    change constantCoeff ((shear m).symm (q i)) = 0
    rw [unshear_apply]
    exact constantCoeff_subst_eq_zero (unshift_has m) (unshift_constant m) (hq₀ i)
  · intro i
    rw [← unshear_subst m hq₀,hs,map_zero]
  intro i
  have hf := ((hc i).trans (he i)).subst_right (unshift_constant m)
  unfold W at hf
  rw [← unshear_apply,← unshear_apply,AlgEquiv.symm_apply_apply] at hf
  exact hf

end UniqueCFT.Rigidity.Approx
end
