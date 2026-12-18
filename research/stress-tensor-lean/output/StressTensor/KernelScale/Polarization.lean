module

public import StressTensor.Joint.Data

/-! Strong shell convergence for one fixed matrix. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer
open scoped Topology

def AtPolarization (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (L : ℝ → ℝ × ℝ) (A : Tensor) (B : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure) : Prop :=
  ∀ {a : ℕ → ℝ} (w : Realization ν p a μ) (x : Point 2) (o : ℕ → Site),
    Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
    ∀ ρ : ℝ, 0 < ρ → Tendsto
      (fun j => Joint.pull w j ρ (Joint.stress_local (L (a j)⁻¹) (a j) (o j) A))
      atTop (𝓝 (bulkMap μ (B x ρ)))

end StressTensor.KernelScale
end
