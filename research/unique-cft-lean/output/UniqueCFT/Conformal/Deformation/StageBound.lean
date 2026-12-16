module

public import UniqueCFT.Conformal.Deformation.Stage

/-!
# Exterior geometric data at one patch

The geometric radius `W`, original dose scale `r`, and refined patch
width `w` are kept separate. The two almost-everywhere bounds remain
valid after any further restriction of the measurement region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Filter Set Tiling

/-- Bounds used for a single input or model at one step of a path. -/
structure StageBound (ρ : Measure Space) (W r w Δ : ℝ) (z b c x₀ : Space)
    (φ d : Space → ℝ) : Prop where
  regular : RegularStage W z b c φ
  support : ∀ᵐ x ∂ρ, d x ≠ 0 → ‖x - z‖ ≤ W
  dose : ∀ᵐ x ∂ρ, ‖x - x₀‖ ≤ 64 * w → |d x * r ^ (3 / 2 - Δ)| ≤ 4

namespace StageBound

variable {ρ : Measure Space} {W r w Δ : ℝ} {z b c x₀ : Space} {φ d : Space → ℝ}

theorem indicator (h : StageBound ρ W r w Δ z b c x₀ φ d) (m : Set Space) :
    StageBound ρ W r w Δ z b c x₀ φ (m.indicator d) := by
  refine ⟨h.regular, ?_, ?_⟩
  · filter_upwards [h.support] with x hx
    intro hd
    exact hx (fun he => hd (by simp [Set.indicator, he]))
  · filter_upwards [h.dose] with x hx
    intro hdist
    by_cases hm : x ∈ m
    · rw [indicator_of_mem hm]
      exact hx hdist
    · rw [indicator_of_notMem hm, zero_mul, abs_zero]
      norm_num

theorem restrict (h : StageBound ρ W r w Δ z b c x₀ φ d) (m : Set Space) :
    StageBound (ρ.restrict m) W r w Δ z b c x₀ φ d :=
  ⟨h.regular, ae_restrict_of_ae h.support, ae_restrict_of_ae h.dose⟩

end StageBound
end UniqueCFT.Observation.Deformation
end
