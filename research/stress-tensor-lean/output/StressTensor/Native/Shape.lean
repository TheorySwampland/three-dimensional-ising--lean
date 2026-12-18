module

public import StressTensor.Native.Sphere

/-! A single traceless tensor window, observed on the exterior of the
unit ball. No dilation eigenvalue, point insertion or detection
assumption is part of this interface. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

structure Shape extends ExteriorForm μ where
  spinFlip : ∀ A G, eval A (outerSpin hμ G) = eval A G
  mirror : ∀ y A G, eval (transform (householder y) A) G = eval A (outerReflect hμ y G)
  symmetric : ∀ A G, eval A.transpose G = eval A G
  traceless : ∀ G, eval 1 G = 0

namespace Shape

variable {hμ} (U : Shape hμ)

theorem W_even (A : Tensor) : UniqueCFT.Radial.Even hμ (U.W A) := by
  apply ext_inner_right ℝ
  intro v
  rw [← (spin hμ).inner_map_map _ v, spin_twice,
    U.toExteriorForm.W_sphere, U.toExteriorForm.W_sphere]
  exact U.spinFlip A (sphereOuter μ v)

theorem W_mirror (y : Point 2) (A : Tensor) :
    U.W (transform (householder y) A) = reflect hμ y (U.W A) := by
  apply ext_inner_right ℝ
  intro v
  rw [← (reflect hμ y).inner_map_map (reflect hμ y (U.W A)) v, reflect_twice,
    U.toExteriorForm.W_sphere, U.toExteriorForm.W_sphere]
  exact U.mirror y A (sphereOuter μ v)

theorem W_symmetric (A : Tensor) : U.W A.transpose = U.W A := by
  apply ext_inner_right ℝ
  intro v
  rw [U.toExteriorForm.W_sphere, U.toExteriorForm.W_sphere, U.symmetric]

theorem W_traceless : U.W 1 = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [U.toExteriorForm.W_sphere, U.traceless, inner_zero_left]

end Shape
end StressTensor.Native
end
