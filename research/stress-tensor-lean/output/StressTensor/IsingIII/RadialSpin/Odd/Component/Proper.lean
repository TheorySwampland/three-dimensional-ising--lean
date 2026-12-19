module

public import StressTensor.IsingIII.RadialSpin.Odd.Component.Main

/-! Rotations in the three coordinate planes suffice for conservation
and for the half-turn action on entries. Neither assertion needs a
choice of reflection parity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    {W : Tensor →ₗ[ℝ] Space μ} {a b : Fin 3}

/-- Differentiate only the proper rotations and apply the Gram identity
to each column of the primary tensor. -/
theorem proper_conserved (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (hp : ∀ A, UniqueCFT.Radial.Primary hμ hcf.1 3 (W A))
    (hr : ∀ i j : Fin 3, i < j → ∀ t A,
      W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A)) :
    Conserved hμ hcf.1 3 (entries W) := by
  refine ⟨entries_symm hs, fun i j => (hp (Matrix.single i j 1)).mode, ?_⟩
  intro j
  let U := W.codRestrict (prim hμ hcf.1 3) hp
  let V (k l : Fin 3) := U (Matrix.single k l 1)
  have hsym (k l : Fin 3) : V k l = V l k := Subtype.ext (entries_symm hs k l)
  have htrace : ∑ i, V i i = 0 := by
    unfold V
    rw [← map_sum, Matrix.sum_single_one]
    exact Subtype.ext ht
  have hg (k l : Fin 3) (hkl : k < l) := generator_action hμ hcf U hkl (hr k l hkl)
  let A := rotations hμ hcf 3
  have hn := column_null A V hsym htrace (hg 0 1 (by decide))
    (hg 0 2 (by decide)) (hg 1 2 (by decide)) j
  rw [Fin.sum_univ_three]
  exact (angular_null hμ hcf A rfl rfl rfl (V 0 j, V 1 j, V 2 j)).mp hn

private theorem half_axis (hab : a < b) (i : Fin 3) :
    (Primary.Frame.rotation a b (Real.pi/2)).mulVec (axis i) =
      (if i = a ∨ i = b then -1 else 1 : ℝ) • axis i := by
  rw [Primary.Frame.rotation_apply]
  have he (k : Fin 3) : planeTurn a b (Real.pi/2) (axis i) k =
      (if k = a ∨ k = b then -1 else 1 : ℝ) * axis i k := by
    by_cases ha : k = a
    · subst k
      rw [planeTurn_i hab.ne, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
      simp
    by_cases hb : k = b
    · subst k
      rw [planeTurn_j hab.ne, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
      simp
    rw [planeTurn_other ha hb]
    simp [ha, hb]
  funext k
  rw [he, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = k
  · rw [hi]
  rw [axis_other hi, mul_zero, mul_zero]

/-- The half-angle parameter π/2 reverses the two axes in the plane.
Each index contributes its own sign. -/
theorem proper_half (hr : ∀ i j : Fin 3, i < j → ∀ t A,
    W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A))
    (hab : a < b) (i j : Fin 3) :
    turn hμ a b (Real.pi/2) (entries W i j) =
      ((if i = a ∨ i = b then -1 else 1 : ℝ) *
        (if j = a ∨ j = b then -1 else 1 : ℝ)) • entries W i j := by
  have he : (Matrix.single i j 1 : Tensor) = Matrix.vecMulVec (axis i) (axis j) :=
    Matrix.single_eq_single_vecMulVec_single i j
  rw [entries, ← hr a b hab, he, transform, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, half_axis hab, half_axis hab, Matrix.smul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, map_smul]

end StressTensor.IsingIII.RadialSpin.Odd
end
