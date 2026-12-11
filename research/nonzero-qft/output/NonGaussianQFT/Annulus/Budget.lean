module

public import NonGaussianQFT.Annulus.BudgetBlock
public import NonGaussianQFT.Annulus.BudgetKeep
public import NonGaussianQFT.Annulus.Visit

/-! The avoidance mass at a pin is bounded by the surviving long
correlation and a controlled contribution from the marks in the shells. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter

/-- A soft marking experiment has the same comparison as a deterministic
one, with the expected pin cost replacing the sum over a fixed set. -/
theorem Mark.attached_keep_le (m : Mark) (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (i : Fin 3) {x : Site} (hw : ∀ w ∈ m.support, 0 < w i) (hx : 0 < x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Grid.attached n i (fun A => if x ∈ A then m.keep A else 0) ≤
      m.long x (reflectSite i x) + pin ν i x * (2 * m.charge (pin ν i)) + ε := by
  rw [m.long_eq ν h]
  exact m.attached_keep_avg_le ν h i hw hx ε hε

/-- For a block centered at the pin, the error relative to its unmarked
mass is bounded by the sum of the shell radii divided by the outer scale. -/
theorem exists_attached_block_le (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Grid.attached n i (fun A => if x ∈ A then (block ν x r j).keep A else 0) ≤
          (block ν x r j).long x (reflectSite i x) +
            pin ν i x * (C * ∑ l ∈ Finset.range j, (r l : ℝ) / s) + ε := by
  obtain ⟨C, hC, hblock⟩ := exists_block_budget ν
  refine ⟨2 * C, by positivity, ?_⟩
  intro s hs i x hx r j hr ε hε
  have hb := hblock s hs i x hx r j hr 0 (by
    rw [latticeRadius_eq_zero.mpr rfl, mul_zero]
    exact Nat.zero_le _)
  rw [sub_zero] at hb
  have hw : ∀ w ∈ (block ν x r j).support, 0 < w i := by
    intro w hw'
    have := hb.1 w hw'
    omega
  filter_upwards [(block ν x r j).attached_keep_le ν h i (x := x) hw (by omega) ε hε] with n hn
  refine hn.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (pin_pos ν i x).le)) le_rfl)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb.2 (by norm_num)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
