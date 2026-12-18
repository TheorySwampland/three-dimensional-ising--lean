module

public import StressTensor.Ward.Product
public import StressTensor.Ward.Covariant

/-! The extra term in a single close detector leg after subtracting
the noise-free spin reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

def noiseLeg (ν : CriticalState) (E : Finset Site) (s : ℕ) (o : Site) (A : Tensor)
    (w : Site → ℝ) (σ : SpinConfiguration) : ℝ :=
  ∫ u, Affine.noisy ν E s o A σ u *
    ⟪detector E (Affine.strength ν s) w, u.1⟫ ∂noise E

def constantLeg (ν : CriticalState) (s : ℕ) (M : ℝ) (A : Tensor) (c : ℝ) :=
  noiseLeg ν (Affine.domain s M) s 0 A (fun _ => c)

end StressTensor.Ward
end
