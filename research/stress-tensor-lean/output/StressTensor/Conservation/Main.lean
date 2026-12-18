module

public import StressTensor.Conservation.Transverse
public import StressTensor.Conservation.Order
public import StressTensor.Conservation.Packet
public import StressTensor.Conservation.Inversion

/-! Conservation on every separated tuple. The stress two-point
calculation gives the zero-norm difference at a plane. Kelvin covariance
and a permutation transport the resulting vanishing divergence to any slot. -/

@[expose] public section
namespace StressTensor.Conservation

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {Δ : ℝ} {K : MixedKernel}

/-- The prescribed lattice limit, primary law and off-diagonal regularity
already imply the full conservation clause. -/
theorem conserved (hl : HasSeparatedLimit ν z ℓ K) (hp : IsPrimary Δ K)
    (hs : IsSmoothOffDiagonal K) (ht : IsSymmetricTraceless K) : IsConserved K :=
  conserved_of_head hl (head_conserved hp hs ht
    (plane_conserved hl hs (tt_transverse hp ht)))

end StressTensor.Conservation
