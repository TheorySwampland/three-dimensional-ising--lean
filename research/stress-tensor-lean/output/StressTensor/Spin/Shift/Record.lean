module

public import StressTensor.Spin.Shift
public import UniqueCFT.Lattice.Signed.Centered
import NonzeroQFT.FreeSpin

/-! Pointwise Hölder control of magnetic predictions conditional on any
fixed finite exterior record. The cylinder probability cancels even if
it is arbitrarily small. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Report.Response UniqueCFT.Entropy
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

private theorem spin_pattern (ν : CriticalState) {S : Finset Site}
    (x : Site) (w : Pattern S) :
    (∫ σ, spinValue σ x * patternInd w σ ∂ν.val.toMeasure) =
      recordMean ν.val {x} S (fun σ => spinValue σ x) w *
        ν.val.toMeasure.real (cylinder w) := by
  have h := spinCov_pattern_right ν (spin_local x) w
  have hs := ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.integral_spinValue ν x
  simp only [spinCov, hs, zero_mul, sub_zero] at h
  exact h

theorem record_shift (ν : CriticalState) :
    ∃ (b : ℕ) (C ζ : ℝ), 0 < b ∧ 0 < C ∧ 0 < ζ ∧
      ∀ r R : ℕ, 0 < r → b * r ≤ R → ∀ x y : Site, latticeRadius (y-x) ≤ r →
        ∀ S : Finset Site, (∀ w ∈ S, R ≤ latticeRadius (w-x)) →
          ∀ σ, |recordPrediction ν.val {x} S (fun τ => spinValue τ x) σ -
            recordPrediction ν.val {y} S (fun τ => spinValue τ y) σ| ≤
              C * ((r : ℝ) / R)^ζ * arm ν R := by
  obtain ⟨b,C,ζ,hb,hc,hζ,h⟩ := shift ν
  refine ⟨b,C,ζ,hb,hc,hζ,?_⟩
  intro r R hr hR x y hxy S hS σ
  let w := readPattern S σ
  have hp := UniqueCFT.Report.pattern_positive ν w
  have ht := h r R hr hR x y hxy S _ (patternInd_local w) hS
  have hi (z : Site) : Integrable (fun τ => spinValue τ z * patternInd w τ) ν.val.toMeasure :=
    ((spin_local z).product (patternInd_local w)).integrable ν.val
  simp only [sub_mul, integral_sub (hi x) (hi y), spin_pattern, size] at ht
  rw [← sub_mul, abs_mul, abs_of_pos hp, patternInd_abs ν w] at ht
  exact le_of_mul_le_mul_right ht hp

end StressTensor.Spin
end
