module

public import StressTensor.Native.Frame
public import StressTensor.Shear.Main
import StressTensor.Primary.Frame.Unique

/-! Lowest radial level of the response to one traceless tensor window.
Only its compression to the unit sphere is needed. No homogeneity of the
response, point value, or choice of a nonzero component is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Extraction

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Native (face face_swap axis_transform)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Radial test with arbitrary constant polarization, after projection
onto the unit sphere. -/
structure Window where
  read : Tensor →ₗ[ℝ] Space μ
  even : ∀ A, spin hμ (read A) = read A
  mirror : ∀ y A, read (transform (householder y) A) = reflect hμ y (read A)
  symmetric : ∀ A, read A.transpose = read A
  traceless : read 1 = 0

namespace Window

variable {hμ} (U : Window hμ) (hcf : IsConformalField μ Δ)

theorem sector : Shear.Sector hμ (U.read face) := by
  refine ⟨U.even face, ?_, ?_, ?_, ?_⟩
  · rw [← U.mirror, axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← U.mirror, axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← U.mirror, axis_transform, ite_eq_left rfl]
  · rw [← U.mirror, Native.face_swap, U.symmetric]

def level (d : ℝ) : Window hμ where
  read := (component hcf.1 d).toLinearMap.comp U.read
  even A := (Shear.component_spin hμ hcf d (U.read A)).trans
    (congrArg (component hcf.1 d) (U.even A))
  mirror y A := (congrArg (component hcf.1 d) (U.mirror y A)).trans
    (Shear.component_reflect hμ hcf y d (U.read A)).symm
  symmetric A := congrArg (component hcf.1 d) (U.symmetric A)
  traceless := by
    change component hcf.1 d (U.read 1) = 0
    rw [U.traceless, map_zero]

@[simp] theorem level_apply (d : ℝ) (A : Tensor) :
    (U.level hcf d).read A = component hcf.1 d (U.read A) := rfl

theorem mode (d : ℝ) (A : Tensor) : Mode hcf.1 d ((U.level hcf d).read A) :=
  component_mode hμ hcf d (U.read A)

theorem zero_of_face (h : U.read face = 0) (A : Tensor) : U.read A = 0 := by
  rw [Primary.Frame.one_component hμ U.read U.mirror U.symmetric h A,
    U.traceless, smul_zero]

theorem below {d : ℝ} (hd : d < 3) (A : Tensor) :
    component hcf.1 d (U.read A) = 0 :=
  (U.level hcf d).zero_of_face
    (Shear.component_zero hcf (Shear.exclusion hμ hcf) U.sector hd) A

end Window
end StressTensor.Extraction
end
