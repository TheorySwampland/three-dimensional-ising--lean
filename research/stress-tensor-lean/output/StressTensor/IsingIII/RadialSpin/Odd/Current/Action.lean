module

public import StressTensor.IsingIII.RadialSpin.Odd.Current.Derivative

/-! Two reflections cancel the common sign. Comparing the derivative
of the rotated polarization with the generator on primary states then
gives the same two-index action for either reflection law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

/-- Both normals in the factorization of a plane rotation are nonzero. -/
theorem signed_turn (W : Tensor →ₗ[ℝ] Space μ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (hij : i ≠ j) (t : ℝ) (A : Tensor) :
    W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A) := by
  have hn : planeNormal i j t ≠ 0 := by
    intro he
    have hu := normal_unit hij t
    simp [he, UniqueCFT.sqLength] at hu
  have hj : axis j ≠ 0 := by
    intro he
    have hu := axis_self j
    rw [he, Pi.zero_apply] at hu
    exact zero_ne_one hu
  have hs : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  rw [Primary.Frame.rotation, ← TwoPoint.transform_comp, hr _ hn, hr _ hj, map_smul,
    smul_smul, hs, one_smul, turn_apply]

private theorem action_of_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Tensor →ₗ[ℝ] E) (T : ℝ → E → E) (D : E → E) (hij : i < j)
    (ht : ∀ t A, U (transform (Primary.Frame.rotation i j t) A) = T t (U A))
    (hd : ∀ v, HasDerivAt (fun t => T t v) ((2 : ℝ) • D v) 0) (k l : Fin 3) :
    D (U (Matrix.single k l 1)) =
      slot i j k (fun r => U (Matrix.single r l 1)) +
      slot i j l (fun r => U (Matrix.single k r 1)) := by
  have h := single_derivative U hij k l
  simp_rw [ht] at h
  exact smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0) ((hd _).unique h)

/-- The infinitesimal action on a tensor-valued primary at any level. -/
theorem generator_action (U : Tensor →ₗ[ℝ] prim hμ hcf.1 d)
    (hij : i < j)
    (ht : ∀ t A, (U (transform (Primary.Frame.rotation i j t) A)).val =
      turn hμ i j t (U A).val) (k l : Fin 3) :
    J hμ hcf d i j (U (Matrix.single k l 1)) =
      slot i j k (fun r => U (Matrix.single r l 1)) +
      slot i j l (fun r => U (Matrix.single k r 1)) := by
  exact action_of_derivative U (fun t => primTurn hμ hcf d i j t) (J hμ hcf d i j)
    hij (fun t A => Subtype.ext (ht t A)) (J_deriv_prim hμ hcf hij.ne) k l

end StressTensor.IsingIII.RadialSpin.Odd
end
