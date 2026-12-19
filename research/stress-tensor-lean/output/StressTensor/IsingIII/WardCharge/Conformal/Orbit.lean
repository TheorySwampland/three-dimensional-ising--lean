module

public import StressTensor.IsingIII.WardCharge.Conformal.Basic

/-! Infinitesimal data of a conformal motion at the finitely many
insertions of one mixed correlation. The finite covariance statement
is only used in a neighborhood of the identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ}

/-- Position, scale and orthogonal frame of a local conformal motion. -/
structure Motion where
  point : ℝ → Point 2 → Point 2
  scale : ℝ → Point 2 → ℝ
  frame : ℝ → Point 2 → Tensor

/-- Only the first derivatives at time zero are needed. -/
structure Motion.At (M : Motion) (g : Generator) (u : Point 2) : Prop where
  point_zero : M.point 0 u = u
  scale_zero : M.scale 0 u = 1
  frame_zero : M.frame 0 u = 1
  point_deriv : HasDerivAt (fun t => M.point t u) (ConformalCharge.velocity g u) 0
  scale_deriv : HasDerivAt (fun t => M.scale t u) (dilation g u) 0
  frame_deriv : HasDerivAt (fun t => M.frame t u) (rotation g u) 0

/-- The conformal covariance law along a curve realizing the chosen
generator at all stress and magnetic insertions. -/
def HasOrbit (Δ : ℝ) (K : MixedKernel) (g : Generator)
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor) : Prop :=
  ∃ M : Motion, (∀ i, M.At g (x i)) ∧ (∀ j, M.At g (y j)) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∏ i, M.scale t (x i) ^ 3) * (∏ j, M.scale t (y j) ^ Δ) *
        K k m (M.point t ∘ x) (M.point t ∘ y) (fun i => transform (M.frame t (x i)) (A i)) =
        K k m x y A

/-- The derivative of the full primary covariance formula. -/
def globalAction (Δ : ℝ) (K : MixedKernel) (g : Generator)
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor) : ℝ :=
  fderiv ℝ (fun z : Config 2 k × Config 2 m => K k m z.1 z.2 A)
    (x,y) (ConformalCharge.velocity g ∘ x, ConformalCharge.velocity g ∘ y) +
    (3 * ∑ i, dilation g (x i) + Δ * ∑ j, dilation g (y j)) * K k m x y A +
    ∑ i, K k m x y
      (Function.update A i (rotation g (x i) * A i - A i * rotation g (x i)))

end StressTensor.IsingIII.WardCharge.Conformal
end
