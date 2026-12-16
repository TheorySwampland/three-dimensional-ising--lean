module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Data.Finsupp.Order

/-! Formal partial derivatives commute with adjoining unused
variables. The derivatives in those extra variables vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finsupp

variable {σ τ R : Type*} [CommRing R]

theorem pderiv_rename_embedding (e : σ ↪ τ) (i : σ) (f : MvPowerSeries σ R) :
    pderiv (e i) (rename e f) = rename e (pderiv i f) := by
  ext d
  rw [coeff_pderiv]
  by_cases hd : d ∈ Set.range (embDomain e : (σ →₀ ℕ) → (τ →₀ ℕ))
  · obtain ⟨u,rfl⟩ := hd
    rw [← embDomain_single,← embDomain_add,coeff_embDomain_rename,coeff_embDomain_rename,
      embDomain_apply_self,coeff_pderiv]
  have h₁ : d ∉ Set.range (mapDomain e : (σ →₀ ℕ) → (τ →₀ ℕ)) := by
    rintro ⟨u,hu⟩
    exact hd ⟨u,(embDomain_eq_mapDomain e u).trans hu⟩
  have h₂ : d+single (e i) 1 ∉ Set.range (mapDomain e : (σ →₀ ℕ) → (τ →₀ ℕ)) := by
    rintro ⟨u,hu⟩
    exact hd (isLowerSet_range_embDomain e le_self_add
      ⟨u,(embDomain_eq_mapDomain e u).trans hu⟩)
  rw [coeff_rename_eq_zero _ _ h₂,coeff_rename_eq_zero _ _ h₁,zero_mul]

theorem pderiv_rename_fresh (e : σ → τ) [Filter.TendstoCofinite e] {j : τ}
    (hj : j ∉ Set.range e) (f : MvPowerSeries σ R) : pderiv j (rename e f) = 0 := by
  ext d
  have h : d+single j 1 ∉ Set.range (mapDomain e : (σ →₀ ℕ) → (τ →₀ ℕ)) := by
    rintro ⟨u,hu⟩
    have he := congrArg (fun p : τ →₀ ℕ => p j) hu
    simp only [mapDomain_of_notMem_range u j hj,Finsupp.add_apply,single_eq_same] at he
    exact Nat.succ_ne_zero _ he.symm
  rw [coeff_pderiv,coeff_rename_eq_zero _ _ h,zero_mul,coeff_zero]

variable [Finite σ]

theorem pderiv_some_rename (i : σ) (f : MvPowerSeries σ R) :
    pderiv (some i) (rename some f) = rename some (pderiv i f) :=
  pderiv_rename_embedding ⟨some,Option.some_injective _⟩ i f

theorem pderiv_none_rename (f : MvPowerSeries σ R) : pderiv none (rename some f) = 0 :=
  pderiv_rename_fresh some (by simp) f

end UniqueCFT.Rigidity.Approx
end
