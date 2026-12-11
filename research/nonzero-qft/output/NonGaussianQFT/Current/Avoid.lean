module

public import NonGaussianQFT.Current.Mark
public import NonGaussianQFT.Current.Visit
public import Mathlib.Algebra.BigOperators.Field

/-! A disclosure law and the surviving pair correlation for a deterministic
set of marks. All sums use the original two vacuum partition functions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
namespace Graph

variable (g : Graph V E)

/-- The probability that the components meeting `W` fill exactly `U`,
when `W ⊆ U ⊆ D`. -/
def vacancy (D W U : Finset V) : ℝ :=
  g.markBlock U W * (g.Z (D \ U) 0 / g.Z D 0) ^ 2

/-- The pair weight after erasing all components meeting `W`. -/
def survival (D W : Finset V) (x y : V) : ℝ :=
  ∑ U ∈ D.powerset with W ⊆ U, g.vacancy D W U * g.corrIn (D \ U) x y

/-- Source-component observables in units of two vacuum partition functions.
The mass of the entire sector is the two-point function. -/
def sourced (D : Finset V) (x y : V) (F : Finset V → ℝ) : ℝ :=
  if x ∈ D ∧ y ∈ D then g.two D (pair x y) 0 (fun n m => F (g.root x n m)) /
    g.Z D 0 ^ 2 else 0

theorem vacancy_nonneg (D W U : Finset V) : 0 ≤ g.vacancy D W U :=
  mul_nonneg (g.markBlock_nonneg U W) (sq_nonneg _)

theorem sum_vacancy {D W : Finset V} (hw : W ⊆ D) :
    (∑ U ∈ D.powerset with W ⊆ U, g.vacancy D W U) = 1 := by
  simp only [vacancy, div_pow, ← mul_div_assoc, ← Finset.sum_div, g.sum_markBlock _ _ hw]
  exact div_self (pow_ne_zero _ (g.Z_pos D).ne')

theorem survival_nonneg (D W : Finset V) (x y : V) : 0 ≤ g.survival D W x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (g.vacancy_nonneg _ _ _) (g.corrIn_nonneg _ _ _)

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
