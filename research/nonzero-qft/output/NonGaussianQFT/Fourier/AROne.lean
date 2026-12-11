module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! A one-sided geometric factorization of exponential damping on the integer line. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

/-- A geometric weight supported on nonnegative integers. -/
def oneSide (ρ : ℝ) (j : ℤ) : ℝ := if 0 ≤ j then ρ ^ j.natAbs else 0

theorem summable_oneSide {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) : Summable (oneSide ρ) := by
  refine ⟨(1 - ρ)⁻¹, (Int.ofNat_injective.hasSum_iff ?_).mp ?_⟩
  · intro j hj
    have hn : ¬ 0 ≤ j := fun h => hj ⟨j.toNat, Int.toNat_of_nonneg h⟩
    simp [oneSide, hn]
  · simpa [Function.comp_def, oneSide] using hasSum_geometric_of_lt_one hp hl

/-- The overlap of two translated one-sided geometric weights is another geometric
series, starting at the later of their two origins. -/
theorem hasSum_oneSide_mul {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (z : ℤ) :
    HasSum (fun j : ℤ => oneSide ρ j * oneSide ρ (j - z)) (ρ ^ z.natAbs / (1 - ρ ^ 2)) := by
  let e : ℕ → ℤ := fun n => n + max z 0
  have he : Function.Injective e := by
    intro m n h
    dsimp [e] at h
    omega
  refine (he.hasSum_iff ?_).mp ?_
  · intro j hj
    by_cases h : 0 ≤ j
    · have hn : ¬ 0 ≤ j - z := by
        intro hz
        exact hj ⟨(j - max z 0).toNat, by dsimp [e]; omega⟩
      simp only [oneSide, ite_eq_right hn, mul_zero]
    · simp [oneSide, h]
  · rw [div_eq_mul_inv]
    refine ((hasSum_geometric_of_lt_one (sq_nonneg ρ)
      (pow_lt_one₀ hp hl (by decide : (2 : ℕ) ≠ 0))).mul_left (ρ ^ z.natAbs)).congr_fun ?_
    intro n
    have h₁ : 0 ≤ e n := by dsimp [e]; omega
    have h₂ : 0 ≤ e n - z := by dsimp [e]; omega
    simp only [Function.comp_apply, oneSide, ite_eq_left h₁, ite_eq_left h₂, ← pow_mul, ← pow_add]
    congr 1
    dsimp [e]
    omega

theorem tsum_oneSide_mul {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (z : ℤ) :
    (∑' j : ℤ, oneSide ρ j * oneSide ρ (j - z)) = ρ ^ z.natAbs / (1 - ρ ^ 2) :=
  (hasSum_oneSide_mul hp hl z).tsum_eq

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
