module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.IsingIII.Moving.Limit

/-! Mixed stress and magnetic moments for arbitrary convergent lattice representatives. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter
open scoped Topology

/-- Every choice of lattice representatives tending to the prescribed
separated positions yields the same mixed kernel on the full mesh. -/
theorem tendsto_moving_moment (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site)
    (hp : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i)))
    (hq : ∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) :
    Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0)
      (𝓝 (T.kernel k m x y A)) := by
  -- The transfer only needs positivity of the two lattice units.
  have _ := hC
  exact StressTensor.IsingIII.Moving.moving_of_stress h ⟨hD, hF⟩ hT k m x y hs A p q hp hq

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MovingSite
