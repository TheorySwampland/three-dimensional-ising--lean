module

public import NonzeroQFT.SelectionSymmetry

/-! The lattice condition for the free Gibbs weight. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem bool_bond_supermodular (a b c d : Bool) :
    let spin (s : Bool) : ℝ := if s then 1 else -1
    spin a * spin b + spin c * spin d ≤
      spin (a ⊓ c) * spin (b ⊓ d) + spin (a ⊔ c) * spin (b ⊔ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Bool.inf_eq_band, Bool.sup_eq_bor]

private theorem free_bond_supermodular {r : ℕ} (σ τ : BoxConfig r)
    (x : ↥(box r)) (y : Site) :
    localSpin .free σ x.val * localSpin .free σ y +
        localSpin .free τ x.val * localSpin .free τ y ≤
      localSpin .free (σ ⊓ τ) x.val * localSpin .free (σ ⊓ τ) y +
        localSpin .free (σ ⊔ τ) x.val * localSpin .free (σ ⊔ τ) y := by
  by_cases hy : y ∈ box r
  · simp only [localSpin, dite_eq_left x.property, dite_eq_left hy, Pi.inf_apply, Pi.sup_apply]
    exact bool_bond_supermodular (σ x) (σ ⟨y, hy⟩) (τ x) (τ ⟨y, hy⟩)
  · simp [localSpin, hy]

/-- The free Gibbs weight is log-supermodular at nonnegative inverse temperature. -/
theorem free_weight_logSupermodular {β : ℝ} (hβ : 0 ≤ β) {r : ℕ} (σ τ : BoxConfig r) :
    weight β .free σ * weight β .free τ ≤
      weight β .free (σ ⊓ τ) * weight β .free (σ ⊔ τ) := by
  simp only [weight_eq_exp_freeEnergyForward, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hβ
  simp only [freeEnergyForward, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  exact free_bond_supermodular σ τ x (x.val + Pi.single i 1)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
