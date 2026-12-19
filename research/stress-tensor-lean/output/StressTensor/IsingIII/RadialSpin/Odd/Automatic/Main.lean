module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Inversion.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Pair.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Rigidity

/-! Automatic primarity for conserved spin-two states at energy three.
Kelvin inversion turns the conservation law into a constraint on
translated primary pairings. It kills both possible lower-level terms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Automatic UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- Either reflection sign is allowed. There is no condition on spin reversal. -/
theorem primary_of_conserved (W : Tensor →ₗ[ℝ] Space μ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (hm : ∀ A, Mode hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (hd : ∀ j, (∑ i, descendant hμ hcf.1 3 (axis i) (W (Matrix.single i j 1))) = 0)
    (A : Tensor) : UniqueCFT.Radial.Primary hμ hcf.1 3 (W A) := by
  let F (d : ℝ) (v : Space μ) : Conservation.Inversion.Components :=
    fun i j x => ⟪entries W i j, fieldAt hμ hcf.1 d v x⟫
  have hsym (d v i j x) : F d v i j x = F d v j i x := by
    unfold F
    rw [entries_symm hs i j]
  have htr (d v x) : (∑ i, F d v i i x) = 0 := by
    unfold F
    rw [← sum_inner, entries_trace ht, inner_zero_left]
  have lift (v : Space μ) (hz : ∀ i j, ⟪entries W i j, v⟫ = 0) : ⟪W A, v⟫ = 0 := by
    rw [sum_entries]
    simp only [sum_inner]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact (real_inner_smul_left (entries W i j) v (A i j)).trans (by rw [hz, mul_zero])
  have he (i j) : Mode hcf.1 3 (entries W i j) := hm (Matrix.single i j 1)
  refine primary_of_pair hμ hcf (hm A) ?_ ?_
  · intro v hv x hx
    have hz := linear_rigidity (F 2 v) (hsym 2 v) (htr 2 v)
      (fun i j => linear_pair hμ hcf (he i j) hv.mode)
      (inverted_divergence hμ hcf W hε hs ht hm hr hd hv)
    exact lift _ (fun i j => hz i j x hx)
  intro v hv x hx
  have hz := quadratic_rigidity (F 1 v) (hsym 1 v) (htr 1 v)
    (fun i j => quadratic_pair hμ hcf (he i j) hv.mode)
    (inverted_divergence hμ hcf W hε hs ht hm hr hd hv)
  exact lift _ (fun i j => hz i j x hx)

end StressTensor.IsingIII.RadialSpin.Odd
end
