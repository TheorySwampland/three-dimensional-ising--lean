module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Shift.Product
public import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Line

/-! A translated exterior test differentiates against a radial mode by
moving the interior insertion in the opposite direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x : Space μ} {G : Ambient μ}

private theorem insert_center (hx : Mode hcf.1 d x) (hG : G ∈ localSpace μ (outside 1)) :
    ⟪G, x.val⟫ = ⟪Odd.insertAt hμ hcf.1 d x 0 (1/2), G⟫ := by
  rw [← outsideAt_zero] at hG
  rw [Odd.insert_pair hμ hcf hx (half_pos one_pos) (half_lt_self one_pos).le hG, real_inner_comm,
    Odd.insertAt, Real.one_rpow, inv_one, one_smul, place_apply, shiftLp_zero,
    Real.log_one, neg_zero, move_zero]

/-- Translating the exterior by `-t • v` gives the positive descendant.
The ambient test need not itself have definite radial energy. -/
theorem shift_pair_deriv (hx : Mode hcf.1 d x) (v : Point 2)
    (hG : ∀ᶠ t : ℝ in 𝓝 0, shiftLp hμ (-(t • v)) G ∈ localSpace μ (outside 1)) :
    HasDerivAt (fun t : ℝ => ⟪shiftLp hμ (-(t • v)) G, x.val⟫)
      ⟪G, (descendant hμ hcf.1 d v x).val⟫ 0 := by
  have h₀ : G ∈ localSpace μ (outside 1) := by simpa using hG.self_of_nhds
  rw [insert_center hμ hcf (descendant_mode hμ hcf hx v) h₀]
  rw [← outsideAt_zero] at h₀
  have hd := Odd.insert_line_deriv hμ hcf hx (half_pos one_pos)
    (half_lt_self one_pos) h₀ v
  rw [HasLineDerivAt] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hG] with t ht
  rw [insert_center hμ hcf hx ht,
    ← (shiftLp hμ (t • v)).inner_map_map _ (shiftLp hμ (-(t • v)) G),
    shift_insert, shiftLp_add, add_neg_cancel, shiftLp_zero, add_zero, zero_add]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
