module

public import UniqueCFT.Analysis.Rigidity.Approx.Last
public import UniqueCFT.Analysis.Rigidity.Approx.Division

/-! A convergent equation in one distinguished variable whose
linear coefficient on the axis is nonzero has a convergent centered
root. Divide the variable itself by the equation. The constant
remainder in that variable gives the required solution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Hensel
open scoped Classical

variable {σ : Type} [Finite σ] {f g : MvPowerSeries (Option σ) ℂ}

theorem Conv.divide_one (hf : Conv f) (hg : Conv g) (h₀ : constantCoeff g = 0)
    (h₁ : coeff (Finsupp.single none 1) g ≠ 0) :
    ∃ (q : MvPowerSeries (Option σ) ℂ) (z : MvPowerSeries σ ℂ),
      Conv q ∧ Conv z ∧ f = q*g + MvPowerSeries.rename some z := by
  have hl : ∀ j < 1, coeff (Finsupp.single none j) g = 0 := by
    intro j hj
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj),Finsupp.single_zero]
    exact h₀
  obtain ⟨q,p,he,hp⟩ := division_poly f h₁ hl
  have hn : p.natDegree = 0 := by
    by_cases hz : p = 0
    · rw [hz,Polynomial.natDegree_zero]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hp))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hn,fromPoly_C] at he
  have hz : ∀ i, coeff (i + Finsupp.single none 1) (MvPowerSeries.rename some (p.coeff 0)) = 0 := by
    intro i
    apply coeff_rename_eq_zero
    rintro ⟨u,hu⟩
    have ht := congrArg (fun d : Option σ →₀ ℕ => d none) hu
    simp only [Finsupp.mapDomain_of_notMem_range u none
      (by simp : none ∉ Set.range (some : σ → Option σ)),Finsupp.add_apply,
      Finsupp.single_eq_same] at ht
    exact Nat.succ_ne_zero _ ht.symm
  obtain ⟨hq,hr⟩ := hf.quotient hg h₁ hl he hz
  refine ⟨q,p.coeff 0,hq,?_,he⟩
  have hv := conv_apply hr (Conv.zero (σ := σ)) (map_zero _)
  rwa [rename_apply (map_zero _)] at hv

theorem Conv.simple_root (hf : Conv f) (h₀ : constantCoeff f = 0)
    (h₁ : coeff (Finsupp.single none 1) f ≠ 0) :
    ∃ z : MvPowerSeries σ ℂ, Conv z ∧ constantCoeff z = 0 ∧
      MvPowerSeries.subst (fun i : Option σ => i.elim z MvPowerSeries.X) f = 0 := by
  obtain ⟨q,z,_,hz,he⟩ := (Conv.X none).divide_one hf h₀ h₁
  exact ⟨z,hz,root_from_division h₀ he⟩

end UniqueCFT.Rigidity.Approx
end
