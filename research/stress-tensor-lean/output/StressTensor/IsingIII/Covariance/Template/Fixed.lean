module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template.Definition
public import Mathlib.Probability.Moments.Variance
import StressTensor.IsingIII.Covariance.Template.Main

/-! Fluctuation of a fixed local tensor, in the prescribed spin law. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template

open QFTInfra.Foundation MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-- The same template and coefficient control both the variance and every
closed interval, uniformly over its center. -/
theorem fixed_template_fluctuation (ν : CriticalState) (B : SpinConfiguration → Site → Tensor)
    (r : ℕ) (C : ℝ) (H : Point 2 → Tensor) (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ variance (templateSum B H a) ν.val.toMeasure ∧
      variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  have h : StressTensor.IsingIII.Covariance.Template.IsFixed ν B r :=
    ⟨hB.locality, hB.translate, hB.flip, hB.inversion, hB.symmetric, hB.trace, hB.centered⟩
  exact StressTensor.IsingIII.Covariance.Template.fluctuation h hm hC hH hs

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template
