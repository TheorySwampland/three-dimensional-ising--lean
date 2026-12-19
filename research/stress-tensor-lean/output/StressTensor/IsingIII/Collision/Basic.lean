module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Higher translation derivatives of separated magnetic moments.
The direction is complex and null for the bilinear Euclidean form. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

/-- Contract the real m-th derivative in slot j with the m-fold tensor
power of z. No conjugation enters the contraction. -/
def D_m (m : ℕ) (K : ∀ k, Config 2 k → ℝ) {k : ℕ}
    (x : Config 2 k) (j : Fin k) (z : Fin 3 → ℂ) : ℂ :=
  ∑ I : Fin m → Fin 3, (∏ i, z (I i)) *
    (iteratedFDeriv ℝ m (K k) x (fun i => Pi.single j (Pi.single (I i) 1)) : ℂ)

/-- The constant higher charge would annihilate every separated moment
in every null direction. -/
def Vanishes (m : ℕ) (K : ∀ k, Config 2 k → ℝ) : Prop :=
  ∀ (k : ℕ) (x : Config 2 k), Function.Injective x →
    ∀ z : Fin 3 → ℂ, (∑ i, z i * z i) = 0 → ∑ j, D_m m K x j z = 0

end StressTensor.IsingIII.Collision
end
