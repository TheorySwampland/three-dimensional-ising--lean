module

public import NonzeroQFT.RegularityAnalytic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! A local analyticity criterion in the basis of ordered cuts. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Metric Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift)
open scoped Topology

/-- Uniform holomorphic extension when one gap between labelled sites
in the coordinate ordering varies, with all other gaps held fixed. -/
def CutSection {n : ℕ} (F : Config 2 n → ℝ) (x : Config 2 n) (p : Fin 3 × Fin n)
    (rank : Fin 3 → Equiv.Perm (Fin n)) : Prop :=
  ∃ δ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (ball 0 δ) ∧ (∀ z ∈ ball 0 δ, ‖G z‖ ≤ B) ∧
    ∀ t : ℝ, |t| < δ → G t = (F (configurationSuffixShift (rank p.1) p.1 p.2.val t y) : ℂ)

end StressTensor.Pointwise
end
