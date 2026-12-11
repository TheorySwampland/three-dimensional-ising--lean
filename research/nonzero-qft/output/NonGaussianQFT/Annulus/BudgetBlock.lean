module

public import NonGaussianQFT.Annulus.BudgetShell
public import NonGaussianQFT.Annulus.Block

/-! Uniform control of the mark supports and of the expected total pin
cost for a finite block of shells. Overlaps need no separation hypothesis,
since the charge of a union is subadditive. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- A block with small shell radii around a displaced center remains
strictly above the reflection plane. Its expected total pin cost is
bounded by a uniform multiple of the sum of relative radii. -/
theorem exists_block_budget (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      ∀ z : Site, 128 * latticeRadius z ≤ s →
        (∀ w ∈ (block ν (x - z) r j).support, (s : ℤ) ≤ 8 * w i) ∧
        (block ν (x - z) r j).charge (pin ν i) ≤ C * ∑ l ∈ Finset.range j, (r l : ℝ) / s := by
  obtain ⟨C, hC, hshell⟩ := exists_shell_pin_le ν
  refine ⟨C, hC, ?_⟩
  intro s _ i x hx r j hr z hz
  have hp : ∀ w, 0 ≤ pin ν i w := fun w => (pin_pos ν i w).le
  induction j with
  | zero => simp [Mark.support, Mark.charge]
  | succ j ih =>
    obtain ⟨hfront, hbudget⟩ := ih fun l hl => hr l (Nat.lt_succ_of_lt hl)
    obtain ⟨hj, hjs⟩ := hr j (Nat.lt_succ_self j)
    have hh : ∀ w ∈ sites (x - z) (r j), (s : ℤ) ≤ 8 * w i :=
      fun _ hw => height_sites_sub hx hjs hz hw
    rw [block_succ, Mark.support_union, Finset.sum_range_succ, mul_add]
    constructor
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hfront w hw
      · exact hh w (step_support _ _ _ hw)
    · exact (Mark.charge_union_le _ _ hp).trans (add_le_add hbudget
        ((step_charge_le _ _ _ _ hp).trans (hshell s (r j) hj (by omega) i (x - z) hh)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
