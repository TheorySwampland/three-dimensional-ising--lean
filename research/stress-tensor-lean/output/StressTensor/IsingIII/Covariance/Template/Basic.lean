module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition

/-! A fixed local tensor on the original lattice. Translation covariance
and finite support are pointwise properties of the spin reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

/-- All conditions concern one tensor, with a radius independent of the mesh.
Spin flip and spatial inversion are separate symmetries. -/
structure IsFixed (ν : CriticalState) (B : SpinConfiguration → Site → Tensor) (r : ℕ) :
    Prop where
  locality : ∀ x σ τ, (∀ y ∈ box r, σ (y + x) = τ (y + x)) → B σ x = B τ x
  translate : ∀ σ x y, B σ (x + y) = B (fun u => σ (u + y)) x
  flip : ∀ σ, B (fun u => !(σ u)) 0 = B σ 0
  inversion : ∀ σ, B (fun u => σ (-u)) 0 = B σ 0
  symmetric : ∀ σ x, (B σ x).IsSymm
  trace : ∀ σ x, (B σ x).trace = 0
  centered : ∀ i j, (∫ σ, B σ 0 i j ∂ν.val.toMeasure) = 0

/-- Two lattice readings in the original spin law. -/
def pair (ν : CriticalState) (B : SpinConfiguration → Site → Tensor) (A D : Tensor)
    (x : Site) : ℝ :=
  ∫ σ, contract A (B σ 0) * contract D (B σ x) ∂ν.val.toMeasure

/-- The full moving separated stress law, without a prescribed representative. -/
def HasMoving (ν : CriticalState) (B : SpinConfiguration → Site → Tensor) (C : ℝ) : Prop :=
  ∀ y : Point 2, y ≠ 0 → ∀ A D : Tensor, A.IsSymm → A.trace = 0 → D.IsSymm → D.trace = 0 →
    ∀ p : ℝ → Site, Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun a => pair ν B A D (p a) / a ^ 6) (𝓝[>] 0)
        (𝓝 (C / radius y ^ 6 * contract A (transform (inversionMatrix y) D)))

/-- Sum of a fixed local tensor against a physical test. -/
def templateSum (B : SpinConfiguration → Site → Tensor) (H : Point 2 → Tensor)
    (a : ℝ) (σ : SpinConfiguration) : ℝ :=
  ∑' x : Site, contract (B σ x) (H (latticePoint a x))

end StressTensor.IsingIII.Covariance.Template
end
