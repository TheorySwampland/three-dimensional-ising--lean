module

public import StressTensor.IsingIII.RadialSpin.Odd.Current.Action
public import StressTensor.IsingIII.RadialSpin.Odd.Current.Column

/-! Conservation of any symmetric traceless primary tensor of radial
energy three, for both the polar and axial reflection laws. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- Each column has zero divergence in the radial Hilbert space.
No spin-reversal condition on the tensor is required. -/
theorem divergence (W : Tensor →ₗ[ℝ] Space μ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ A, W A.transpose = W A) (h₁ : W 1 = 0)
    (hp : ∀ A, UniqueCFT.Radial.Primary hμ hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (j : Fin 3) :
    (∑ i, descendant hμ hcf.1 3 (axis i) (W (Matrix.single i j 1))) = 0 := by
  let U := W.codRestrict (prim hμ hcf.1 3) hp
  let V (k l : Fin 3) := U (Matrix.single k l 1)
  have hsym (k l : Fin 3) : V k l = V l k := by
    apply Subtype.ext
    change W (Matrix.single k l 1) = W (Matrix.single l k 1)
    rw [← Matrix.transpose_single, hs]
  have htrace : ∑ i, V i i = 0 := by
    unfold V
    rw [← map_sum, Matrix.sum_single_one]
    exact Subtype.ext h₁
  have hg (k l : Fin 3) (hkl : k < l) :=
    generator_action hμ hcf U hkl (signed_turn hμ W hε hr hkl.ne)
  let A := rotations hμ hcf 3
  have hn := column_null A V hsym htrace (hg 0 1 (by decide))
    (hg 0 2 (by decide)) (hg 1 2 (by decide)) j
  rw [Fin.sum_univ_three]
  exact (angular_null hμ hcf A rfl rfl rfl (V 0 j, V 1 j, V 2 j)).mp hn

end StressTensor.IsingIII.RadialSpin.Odd
end
