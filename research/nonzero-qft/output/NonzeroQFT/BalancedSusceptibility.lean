module

public import NonzeroQFT.SelectionGrowth
public import NonzeroQFT.BalancedLower

/-! Summing a one-scale lattice power bound on three-dimensional cube shells. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem mem_box_iff_latticeRadius_le {n : ℕ} {x : Site} : x ∈ box n ↔ latticeRadius x ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, latticeRadius, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    have := h i
    omega
  · intro h i
    have := h i
    omega

theorem mem_susceptibilityShell_succ_iff {n : ℕ} {x : Site} : x ∈ susceptibilityShell (n+1) ↔ latticeRadius x = n+1 := by
  rw [susceptibilityShell, Nat.add_sub_cancel, Finset.mem_sdiff, mem_box_iff_latticeRadius_le, mem_box_iff_latticeRadius_le]
  omega

theorem card_susceptibilityShell_succ (n : ℕ) : (susceptibilityShell (n+1)).card = 24*(n+1)^2 + 2 := by
  have hsub : box n ⊆ box (n+1) := fun _ hx => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hx).trans n.le_succ)
  have hcard (r : ℕ) : (box r).card = (2*r+1)^3 := by
    have hi : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
    simp [box, hi]
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcard,hcard] at h
  change (box (n+1) \ box n).card = _
  nlinarith only [h]

/-- The pointwise critical upper bound C/r gives an absolute quadratic box
susceptibility bound, uniformly over all integer radii. -/
theorem boxSusceptibility_quadratic_of_inverse_radius (ν : CriticalState) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ x : Site, x ≠ 0 → spinCorrelation ν x ≤ C / (latticeRadius x : ℝ)) :
    ∀ n : ℕ, 0 < n → boxSusceptibility ν n ≤ (1+26*C)* (n:ℝ)^2 := by
  have hstep (n : ℕ) : (∑ x ∈ susceptibilityShell (n+1), spinCorrelation ν x) ≤ 26*C*((n:ℝ)+1) := by
    let m : ℝ := (n:ℝ)+1
    have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm' : 0 < m := zero_lt_one.trans_le hm
    calc
      _ ≤ ∑ _x ∈ susceptibilityShell (n+1), C/m := by
        apply Finset.sum_le_sum
        intro x hx
        have hr := mem_susceptibilityShell_succ_iff.mp hx
        have hx' : x ≠ 0 := fun he => by have := latticeRadius_eq_zero.mpr he; omega
        simpa [m,hr] using hG x hx'
      _ = (24*m^2+2)*(C/m) := by simp [m, card_susceptibilityShell_succ]
      _ ≤ 26*C*((n:ℝ)+1) := by
        change _ ≤ 26*C*m
        rw [← mul_div_assoc, div_le_iff₀ hm']
        nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 2) hm)) hC]
  have hall (n : ℕ) : boxSusceptibility ν n ≤ 1 + 26*C*(n:ℝ)^2 := by
    induction n with
    | zero =>
      have hbox : box 0 = {0} := by
        ext x
        simp [mem_box_iff_latticeRadius_le]
      simp [boxSusceptibility,hbox]
    | succ n ih =>
      rw [boxSusceptibility_succ_eq_shell_add]
      have h := add_le_add (hstep n) ih
      push_cast
      exact h.trans (by nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)])
  intro n hn
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (hall n).trans (by nlinarith [one_le_pow₀ (n := 2) h1])

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
