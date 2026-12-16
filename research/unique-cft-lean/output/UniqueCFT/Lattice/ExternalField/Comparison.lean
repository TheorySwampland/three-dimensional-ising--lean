module

public import UniqueCFT.Lattice.ExternalField.Ghost
import Mathlib.Tactic.Abel

/-!
# Comparison of partition function cross ratios

For nonnegative `h` and `k`, the four weights `Z(g ± h ± k)` have
smaller odds ratio than the weights with `g = 0`. The supports of the
two perturbations may overlap. The couplings can be directed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- The two perturbations form a table with zero-field reference weights
`Z(h+k)` and `Z(h-k)`. Apply Ding–Song–Sun at an auxiliary vertex carrying
the sign of `k`, using the freedom to shift the field at this vertex. -/
theorem part_extreme_le_zero (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    part J (g + h + k) * part J (g - h - k) /
      (part J (g + h - k) * part J (g - h + k)) ≤
    part J (h + k) * part J (h + k) / (part J (h - k) * part J (h - k)) := by
  apply odds_le_of_bias_gap (part_pos _ _) (part_pos _ _) (part_pos _ _) (part_pos _ _)
    (part_pos _ _) (part_pos _ _)
  intro t
  have h₀ : 0 ≤ Ghost.field h 0 := by
    rintro (_ | i)
    · exact le_rfl
    · exact hh i
  have hadd : Ghost.field g t + Ghost.field h 0 = Ghost.field (g + h) t := by
    funext i
    cases i <;> simp [Ghost.field]
  have hsub : Ghost.field g t - Ghost.field h 0 = Ghost.field (g - h) t := by
    funext i
    cases i <;> simp [Ghost.field]
  have hi := influence (Ghost.join J k) (Ghost.join_nonneg hJ hk)
    (Ghost.field g t) (Ghost.field h 0) h₀ none
  simpa only [hadd, hsub, mean_neg, Ghost.mean_eq_bias, neg_zero, Real.exp_zero, one_mul] using hi

/-- Symmetric formulation for taking a common pinning limit on the two
sides of the inequality. -/
theorem part_extreme_le_part (J : V → V → ℝ) (hJ : ∀ i j, 0 ≤ J i j)
    (g h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    part J (g + h + k) * part J (g - h - k) /
      (part J (g + h - k) * part J (g - h + k)) ≤
    part J (0 + h + k) * part J (0 - h - k) /
      (part J (0 + h - k) * part J (0 - h + k)) := by
  rw [zero_add, zero_sub, show -h - k = -(h + k) by abel, part_neg,
    show -h + k = -(h - k) by abel, part_neg]
  exact part_extreme_le_zero J hJ g h k hh hk

end UniqueCFT.Mixing
end
