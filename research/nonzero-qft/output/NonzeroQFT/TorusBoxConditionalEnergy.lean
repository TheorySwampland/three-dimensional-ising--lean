module

public import Code.Ising.Gibbs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bond-weight form of the three-dimensional dyadic torus Gibbs law, and its
normalization in terms of squared spin gradients. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.Ising

local notation "Torus" k => Fin 3 → ZMod (2 ^ (k + 2))

/-- The unnormalized periodic nearest-neighbor Boltzmann factor. -/
def torusBoxGibbsWeight (β : ℝ) {k : ℕ} (σ : (Torus k) → Bool) : ℝ :=
  Real.exp (β * ∑ x, ∑ j : Fin 3, spin σ x * spin σ (x + Pi.single j 1))

/-- The periodic two-point function in the positively oriented bond normalization. -/
def torusBoxTwoPoint (β : ℝ) {k : ℕ} (x y : Torus k) : ℝ :=
  (∑ σ, (spin σ x * spin σ y) * torusBoxGibbsWeight β σ) / ∑ σ : (Torus k) → Bool, torusBoxGibbsWeight β σ

/-- The squared-gradient density differs from the oriented-bond density by one
constant independent of the spin configuration. -/
theorem torusBox_exp_dirichlet_eq (β : ℝ) {k : ℕ} (σ : (Torus k) → Bool) :
    Real.exp (-(β / 2) * ∑ x, ∑ j : Fin 3,
      (spin σ x - spin σ (x + Pi.single j 1)) * (spin σ x - spin σ (x + Pi.single j 1))) =
      Real.exp (-β * Fintype.card (Torus k) * 3) * torusBoxGibbsWeight β σ := by
  have h (x y : Torus k) : (spin σ x - spin σ y) * (spin σ x - spin σ y) =
      2 - 2 * (spin σ x * spin σ y) := by nlinarith [spin_sq σ x, spin_sq σ y]
  simp only [h, torusBoxGibbsWeight, ← Real.exp_add, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  congr 1
  ring

/-- The normalized two-spin expectation is unchanged by this factor. -/
theorem torusBox_dirichlet_twoPoint_eq (β : ℝ) {k : ℕ} (x y : Torus k) :
    let W := fun σ : (Torus k) → Bool => Real.exp (-(β / 2) * ∑ u, ∑ j : Fin 3,
      (spin σ u - spin σ (u + Pi.single j 1)) * (spin σ u - spin σ (u + Pi.single j 1)))
    (∑ σ, W σ * spin σ x * spin σ y) / (∑ σ, W σ) = torusBoxTwoPoint β x y := by
  dsimp only
  let C := Real.exp (-β * Fintype.card (Torus k) * 3)
  simp_rw [torusBox_exp_dirichlet_eq β]
  change (∑ σ, C * torusBoxGibbsWeight β σ * spin σ x * spin σ y) /
    (∑ σ, C * torusBoxGibbsWeight β σ) = _
  rw [← Finset.mul_sum]
  have hσ (σ : (Torus k) → Bool) : C * torusBoxGibbsWeight β σ * spin σ x * spin σ y =
      C * ((spin σ x * spin σ y) * torusBoxGibbsWeight β σ) := by ring
  simp_rw [hσ]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
