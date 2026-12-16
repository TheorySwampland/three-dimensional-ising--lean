module

public import UniqueCFT.Conformal.Special

/-! Scalar infinitesimal covariance for the special conformal group.
The vector field and weights are polynomial, even at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Infinitesimal special conformal motion in direction `b`. -/
def wardVector (b y : Point 2) : Point 2 :=
  (2 * (b ⬝ᵥ y)) • y - sqLength y • b

/-- The Ward identity acts on the joint derivative of each separated kernel.
Each insertion contributes the same real scalar dimension. -/
def WardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x → ∀ b : Point 2,
    fderiv ℝ (K n) x (fun i => wardVector b (x i)) + (2 * Δ * ∑ i, b ⬝ᵥ x i) * K n x = 0

end UniqueCFT
end
