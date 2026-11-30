module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! A boundary-independent bound for the finite-box magnetization. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Every finite-box one-spin expectation lies in `[-1, 1]`, including at an
exterior site. This bound holds at every inverse temperature. -/
theorem boxExpectation_localSpin_abs_le_one (r : ℕ) (β : ℝ) (bc : Boundary) (x : Site) :
    |boxExpectation r β bc (fun σ => localSpin bc σ x)| ≤ 1 := by
  have hZ : 0 < ∑ σ : BoxConfig r, weight β bc σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hspin (σ : BoxConfig r) : |localSpin bc σ x| ≤ 1 := by
    unfold localSpin
    split
    · split <;> norm_num
    · cases bc <;> norm_num
  rw [boxExpectation, abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).2
  rw [one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have hw : 0 < weight β bc σ := Real.exp_pos _
  rw [abs_mul, abs_of_pos hw]
  exact mul_le_of_le_one_left hw.le (hspin σ)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
