module

public import UniqueCFT.Model.ExponentComparison
public import UniqueCFT.Model.ExponentTransfer
public import UniqueCFT.Lattice.BubbleSliding

/-! Any regular-variation index of a variance probe lies between the same
two strict powers as the square root of the axial spin correlation. The
bound works uniformly in the probe, without identifying a scaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)

/-- In magnetic units the variance probe compares directly with the
square root of the axial correlation. -/
theorem eventually_axial_root_comparison (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a ∧
      Real.sqrt (axialCorrelation ν ⌊1 / a⌋₊) ≤ C * normalization ν p a ∧
      normalization ν p a ≤ C * Real.sqrt (axialCorrelation ν ⌊1 / a⌋₊) := by
  obtain ⟨C, hC, h⟩ := eventually_axial_comparison_pos ν p
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [h] with a ⟨ha, hu, hl⟩
  refine ⟨ha, ?_, ?_⟩
  · simpa only [Real.sqrt_mul hC.le, Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt hu
  · simpa only [Real.sqrt_mul hC.le, Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt hl

/-- The constants bounding every possible spin exponent depend only
on the state and can be taken from its axial power estimates. -/
theorem uniform_spin_exponent_bounds_of_sliding (ν : CriticalState)
    (h : TwoPoint.RootSlidingPower ν) :
    ∃ α γ : ℝ, 1 / 2 < α ∧ α < γ ∧ γ < 3 / 4 ∧
      ∀ (p : NormalizationTest) (Δ : ℝ), HasScalingExponent ν p Δ → α ≤ Δ ∧ Δ ≤ γ := by
  obtain ⟨α, γ, A, hα, hαγ, hγ, hA, hs⟩ := h
  refine ⟨α, γ, hα, hαγ, hγ, fun p Δ hΔ => ?_⟩
  obtain ⟨C, hC, hcomp⟩ := eventually_axial_root_comparison ν p
  exact exponent_between_sliding_powers
    (q := fun r => Real.sqrt (axialCorrelation ν ⌊r⌋₊)) (Z := normalization ν p)
    hA hC hcomp hs hΔ

/-- In particular a spin exponent cannot reach either endpoint. -/
theorem spin_exponent_bounds_of_sliding (ν : CriticalState) (p : NormalizationTest)
    (Δ : ℝ) (hΔ : HasScalingExponent ν p Δ) (h : TwoPoint.RootSlidingPower ν) :
    1 / 2 < Δ ∧ Δ < 3 / 4 := by
  obtain ⟨_, _, hl, _, hu, hb⟩ := uniform_spin_exponent_bounds_of_sliding ν h
  exact ⟨hl.trans_le (hb p Δ hΔ).1, (hb p Δ hΔ).2.trans_lt hu⟩

end UniqueCFT
end
