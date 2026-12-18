module

public import StressTensor.Primary.Axis
public import StressTensor.Primary.Cocycle

/-! Successive extraction of magnetic pairs transfers the primary law to
every finite number of stress insertions. The induction uses no regularity
at a collision and no radial spectrum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Δ c : ℝ} {K : MixedKernel}

/-- Covariance in all stress and magnetic slots, at separated points only.
The shear coefficient needs to be nonzero but is not prescribed. -/
theorem primary (hc : c ≠ 0) (hs : IsSymmetricTraceless K) (hr : Regular K)
    (hm : IsConformallyCovariant Δ (magneticKernel K)) (hz : Small Δ K) (hf : Fusion Δ K c) :
    IsPrimary Δ K := by
  have hS := similar hm hf hc hs
  have hi (k : ℕ) : Inverts Δ K k := by
    induction k with
    | zero => exact (zero_covariance hm).2
    | succ k ih =>
      exact inverts_of_axial hs (hS (k+1)) (axial ih (hS k) hr hz hf hc hs)
  intro k m x y h A
  exact ⟨hS k x y h A, hi k x y h A⟩

end StressTensor.Primary
end
