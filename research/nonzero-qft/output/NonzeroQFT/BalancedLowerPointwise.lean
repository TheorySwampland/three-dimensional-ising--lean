module

public import NonzeroQFT.BalancedSusceptibility

/-! The inverse-square lower bound on the critical two-point function gives
uniform lower mass on nonzero shells of the three-dimensional lattice. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem boxSusceptibility_linear_of_inverse_square_radius (ν : CriticalState) {c : ℝ}
    (hc : 0 ≤ c)
    (hG : ∀ x : Site, x ≠ 0 → c / (latticeRadius x : ℝ)^2 ≤ spinCorrelation ν x)
    (n : ℕ) : 24 * c * n ≤ boxSusceptibility ν n := by
  apply boxSusceptibility_linear_lower_of_shell ν _ n
  intro r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hpositive : (0 : ℝ) < ((s + 1 : ℕ) : ℝ)^2 := by positivity
  calc
    24 * c ≤ (24 * ((s + 1 : ℕ) : ℝ)^2 + 2) * (c / ((s + 1 : ℕ) : ℝ)^2) := by
      rw [← mul_div_assoc, le_div_iff₀ hpositive]
      nlinarith
    _ = ∑ _x ∈ susceptibilityShell (s + 1), c / ((s + 1 : ℕ) : ℝ)^2 := by
      simp [card_susceptibilityShell_succ]
    _ ≤ ∑ x ∈ susceptibilityShell (s + 1), spinCorrelation ν x := by
      apply Finset.sum_le_sum
      intro x hx
      have hR := mem_susceptibilityShell_succ_iff.mp hx
      have hx' : x ≠ 0 := by
        intro he
        have := latticeRadius_eq_zero.mpr he
        omega
      simpa only [hR] using hG x hx'

end ConstructiveQFT.Model.Ising3D.ScalingLimit
