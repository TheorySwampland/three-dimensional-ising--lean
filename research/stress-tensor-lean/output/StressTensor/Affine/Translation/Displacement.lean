module

public import StressTensor.Affine.Exchange.Input

/-! Displacing one origin of a mixed grid increment adds a constant
velocity. This estimate is in the first absolute moment before the
exterior magnetic probe is paired with the increment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size)

def Displacement (ν : CriticalState) (A : Tensor) : Prop :=
  ∃ η κ B : ℝ, 0 < η ∧ 0 < κ ∧ 0 ≤ B ∧
    ∀ᶠ s : ℕ in atTop, ∀ (t : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s →
      64*(t:ℝ) ≤ R → R/t ≤ (s:ℝ)^η →
      ∀ (m : Exchange.Mode) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
        size ν (Exchange.mixed ν m (outerBox R) s t x y (fun _ => velocity A x y)) ≤
          B * (R/t) * (s:ℝ)^(-κ)

end StressTensor.Affine.Translation
end
