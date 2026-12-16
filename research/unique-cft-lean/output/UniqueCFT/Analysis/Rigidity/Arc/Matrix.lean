module

public import UniqueCFT.Analysis.Rigidity.Arc.Criterion
public import UniqueCFT.Analysis.Rigidity.Arc.Formal
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! The simultaneous formal matrix satisfies homogeneous dependence
relations for all skew entries. This uses finite-order arc tests only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries

variable {σ : Type}

theorem residual_series (σ : Type) : Residual ℂ (MvPowerSeries σ ℂ) := by
  intro p
  refine ⟨constantCoeff p,?_⟩
  change ¬ IsUnit (p - C (constantCoeff p))
  rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
  exact not_isUnit_zero

theorem formal_dependent [Fintype σ] (f : σ → MvPowerSeries σ ℂ)
    (D : σ → σ → MvPowerSeries σ ℂ) (a : σ → σ → ℂ)
    (h : ∀ N : ℕ, ∃ g : σ → σ → MvPowerSeries σ ℂ,
      (∀ i j, constantCoeff (g i j) = a i j) ∧
      ∀ n ≤ N, ∀ φ : MvPowerSeries σ ℂ →ₐ[ℂ] Jet ℂ n,
        IsLocalHom φ → (∀ i, φ (f i) = 0) →
        ∀ i j, φ ((∑ l, g i l * D l j) - ∑ l, g j l * D l i) = 0) :
    ∃ g : σ → σ → MvPowerSeries σ ℂ,
      (∀ i j, constantCoeff (g i j) = a i j) ∧
      ∀ i j, Dependent f ((∑ l, g i l * D l j) - ∑ l, g j l * D l i) := by
  have : IsDomain (MvPowerSeries σ ℂ) := NoZeroDivisors.to_isDomain _
  obtain ⟨g,hg,he⟩ := formal f D a h
  exact ⟨g,hg,fun i j => dependent_of_jets (residual_series σ)
    (fun n φ hl hf => he n φ hl hf i j)⟩

end UniqueCFT.Rigidity.Arc
end
