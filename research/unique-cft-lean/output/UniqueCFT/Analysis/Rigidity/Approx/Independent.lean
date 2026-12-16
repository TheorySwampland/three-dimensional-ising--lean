module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! A zero formal partial derivative in characteristic zero excludes
every monomial involving that coordinate. Updating this coordinate
of a centered substitution therefore preserves the entire equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries
open scoped Classical

variable {σ τ : Type} {f : MvPowerSeries σ ℂ} {i : σ}

theorem absent_of_pderiv (hf : pderiv i f = 0) (d : σ →₀ ℕ)
    (hd : coeff d f ≠ 0) : i ∉ d.support := by
  intro hi
  have he : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨e,he⟩ := le_iff_exists_add.mp he
  have h := congrArg (coeff e) hf
  rw [coeff_pderiv,map_zero,add_comm e,← he] at h
  have hn : (e i : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_one (R := ℂ),← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact hd ((mul_eq_zero.mp h).resolve_right hn)

theorem subst_independent [Finite σ] {a b : σ → MvPowerSeries τ ℂ}
    (hf : pderiv i f = 0) (ha : ∀ j, constantCoeff (a j) = 0)
    (hb : ∀ j, constantCoeff (b j) = 0) (he : ∀ j, j ≠ i → a j = b j) :
    subst a f = subst b f := by
  ext e
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply finsum_congr
  intro d
  by_cases hd : coeff d f = 0
  · rw [hd,zero_smul,zero_smul]
  have hp : (d.prod fun j k => a j ^ k) = (d.prod fun j k => b j ^ k) := by
    unfold Finsupp.prod
    refine Finset.prod_congr rfl fun j hj => ?_
    change a j ^ d j = b j ^ d j
    rw [he j (ne_of_mem_of_not_mem hj (absent_of_pderiv hf d hd))]
  rw [hp]

end UniqueCFT.Rigidity.Approx
end
