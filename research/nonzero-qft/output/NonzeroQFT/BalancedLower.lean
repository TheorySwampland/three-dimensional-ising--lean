module

public import NonzeroQFT.SelectionGibbs

/-! A lower bound on the mass of each disjoint lattice shell gives absolute
linear growth of the box susceptibility. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The sites at positive lattice radius `r`, the difference of consecutive
closed cubes. The shell at radius zero is empty. -/
def susceptibilityShell (r : ℕ) : Finset Site := box r \ box (r - 1)

private theorem box_subset_succ (r : ℕ) : box r ⊆ box (r + 1) := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  obtain ⟨hl, hu⟩ := hx i
  constructor <;> omega

/-- Consecutive susceptibilities differ by exactly the mass of one shell. -/
theorem boxSusceptibility_succ_eq_shell_add (ν : CriticalState) (r : ℕ) :
    boxSusceptibility ν (r + 1) =
      (∑ x ∈ susceptibilityShell (r + 1), spinCorrelation ν x) + boxSusceptibility ν r := by
  simpa only [boxSusceptibility, susceptibilityShell, Nat.add_sub_cancel] using
    (Finset.sum_sdiff (f := spinCorrelation ν) (box_subset_succ r)).symm

/-- Summing a uniform lower bound over the disjoint annular layers. -/
theorem boxSusceptibility_lower_of_shell (ν : CriticalState) {r : ℕ} {c : ℝ}
    (hshell : ∀ n : ℕ, r < n → c ≤ ∑ x ∈ susceptibilityShell n, spinCorrelation ν x)
    (n : ℕ) (hn : r ≤ n) :
    boxSusceptibility ν r + c * ((n : ℝ) - r) ≤ boxSusceptibility ν n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [boxSusceptibility_succ_eq_shell_add]
    have hs := hshell (n + 1) (Nat.lt_succ_of_le hn)
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hs]

/-- A positive lower bound on all sufficiently large shell masses yields a
positive absolute lower bound on the susceptibility divided by its radius. -/
theorem exists_boxSusceptibility_linear_lower_of_shell (ν : CriticalState) {r : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hshell : ∀ n : ℕ, r < n → c ≤ ∑ x ∈ susceptibilityShell n, spinCorrelation ν x) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 2 * r ≤ n → a * n ≤ boxSusceptibility ν n := by
  refine ⟨c / 2, half_pos hc, fun n hn => ?_⟩
  have hle : r ≤ n := by omega
  have h := boxSusceptibility_lower_of_shell ν hshell n hle
  have hr : 2 * (r : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ boxSusceptibility ν r :=
    Finset.sum_nonneg (fun x _ => ν.spinCorrelation_nonneg x)
  calc
    c / 2 * (n : ℝ) = c * ((n : ℝ) / 2) := by ring
    _ ≤ c * ((n : ℝ) - r) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith
    _ ≤ boxSusceptibility ν r + c * ((n : ℝ) - r) := le_add_of_nonneg_left hnonneg
    _ ≤ boxSusceptibility ν n := h

/-- If every positive radius contributes the same positive mass, the linear
lower bound holds with that constant at every radius. -/
theorem boxSusceptibility_linear_lower_of_shell (ν : CriticalState) {c : ℝ}
    (hshell : ∀ n : ℕ, 0 < n → c ≤ ∑ x ∈ susceptibilityShell n, spinCorrelation ν x)
    (n : ℕ) :
    c * n ≤ boxSusceptibility ν n := by
  have h := boxSusceptibility_lower_of_shell ν hshell n (Nat.zero_le n)
  simp only [Nat.cast_zero, sub_zero] at h
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun x _ => ν.spinCorrelation_nonneg x))).trans h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
