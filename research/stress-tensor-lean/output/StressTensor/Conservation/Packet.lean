module

public import StressTensor.Conservation.Packet.Smooth
import StressTensor.Conservation.Isolate

/-! A plane separating one stress from all other insertions suffices for
conservation. The finite difference whose pairing tends to the divergence
has vanishing reflection norm by the transverse two-point identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}

/-- The mixed word on the positive side can have arbitrary lengths and
polarizations. A single use of the reflected Gram bound transfers the TT
divergence to that word. -/
theorem plane_conserved (hl : HasSeparatedLimit ν z ℓ K) (hs : IsSmoothOffDiagonal K)
    (ht : IsTTTransverse K) : IsPlaneConserved K := by
  intro k m x p q h hx hp hq A b
  let w : PositiveWord := ⟨k, m, p, q, A, (head_separated_iff.mp h).1, hp, hq⟩
  exact Packet.vanishing_of_gram hl (Packet.moving x hx b) w
    (Packet.action_slope hs hx b w) (Packet.gram_limit hs ht hx b)

end StressTensor.Conservation
end
