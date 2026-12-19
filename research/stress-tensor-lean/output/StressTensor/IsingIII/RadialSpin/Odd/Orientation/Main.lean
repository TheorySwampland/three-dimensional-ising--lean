module

public import StressTensor.IsingIII.RadialSpin.Odd.Orientation.Central
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Coordinate rotations determine how an arbitrary reflection followed by
spatial inversion acts on the tensor multiplet. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {W : Tensor →ₗ[ℝ] Space μ}
    (hr : ∀ i j : Fin 3, i < j → ∀ t A,
      W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A))

include hr

private theorem inverted_axis (A : Tensor) :
    W (transform (householder (axis 0)) A) = invert hμ (reflect hμ (axis 0) (W A)) := by
  rw [inverted_axis_turn, ← hr 1 2 (by decide), inverted_axis_matrix]
  simp only [transform, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem rotated_mirror {w : Point 2}
    (hw : ∀ A, W (transform (householder w) A) = invert hμ (reflect hμ w (W A)))
    {i j : Fin 3} (hij : i < j) (t : ℝ) (A : Tensor) :
    W (transform (householder (planeTurn i j t w)) A) =
      invert hμ (reflect hμ (planeTurn i j t w) (W A)) := by
  let Q := Primary.Frame.rotation i j t
  let B := transform Q.transpose A
  have he : A = transform (Primary.Frame.rotation i j t) B := by
    change A = transform Q (transform Q.transpose A)
    rw [TwoPoint.transform_comp, mul_eq_one_symm (Primary.Frame.rotation_orthogonal i j t),
      TwoPoint.transform_id]
  rw [he, Primary.Frame.rotation_transform, hr i j hij, hw, hr i j hij,
    Primary.Frame.turn_reflect, invert_turn]

/-- For a rank-two tensor, the proper rotation opposite to a nontrivial
mirror induces the same action on polarizations as the mirror itself. -/
theorem inverted_mirror (w : Point 2) (hw : w ≠ 0) (A : Tensor) :
    W (transform (householder w) A) = invert hμ (reflect hμ w (W A)) := by
  obtain ⟨a,b,r,hr₀,rfl⟩ := Primary.Frame.decompose w hw
  have h₁ := rotated_mirror hμ hr (inverted_axis hμ hr) (i := 0) (j := 1) (by decide) a
  have h₂ := rotated_mirror hμ hr h₁ (i := 1) (j := 2) (by decide) b
  have hm (u : Point 2) : householder (r • u) = householder u :=
    congrArg UniqueCFT.Coupling.Rigid.Q (mirror_normal_smul u hr₀)
  rw [hm, reflect_normal_smul hμ _ hr₀, h₂]

end StressTensor.IsingIII.RadialSpin.Odd
end
