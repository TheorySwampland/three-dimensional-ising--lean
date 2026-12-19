module

public import StressTensor.IsingIII.OPE.Buffered.Average
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! The isotropic second moment is preserved under changes of orthonormal
frame. The angular law can be discrete and need not itself be invariant. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open MeasureTheory Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct)
open scoped Matrix.Norms.Elementwise

/-- Evaluate the second moment in two arbitrary directions. -/
private theorem moment_bilinear {ω : Measure (Point 2)} [IsFiniteMeasure ω]
    (hu : ∀ᵐ u ∂ω, radius u = 1)
    (hm : ∀ i j : Fin 3, (∫ u, u i * u j ∂ω) = if i = j then (1 : ℝ) / 3 else 0)
    (x y : Point 2) :
    (∫ u, (x ⬝ᵥ u) * (u ⬝ᵥ y) ∂ω) = (1 : ℝ) / 3 * (x ⬝ᵥ y) := by
  have hi := integrable_on_directions (E := Tensor) (P := fun u => vecMulVec u u)
    (continuous_id.matrix_vecMulVec continuous_id).continuousOn hu
  have hd : (∫ u, vecMulVec u u ∂ω) = ((1 : ℝ) / 3) • (1 : Tensor) := by
    ext i j
    have he := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hi
    change (∫ u, u i * u j ∂ω) = (∫ u, vecMulVec u u ∂ω) i j at he
    rw [← he, hm, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  let T : Tensor →ₗ[ℝ] ℝ := {
    toFun A := (x ᵥ* A) ⬝ᵥ y
    map_add' A B := by rw [vecMul_add, add_dotProduct]
    map_smul' c A := by
      change (x ᵥ* (c • A)) ⬝ᵥ y = c • ((x ᵥ* A) ⬝ᵥ y)
      rw [vecMul_smul, smul_dotProduct] }
  have ht := T.toContinuousLinearMap.integral_comp_comm hi
  change (∫ u, (x ᵥ* vecMulVec u u) ⬝ᵥ y ∂ω) =
    (x ᵥ* (∫ u, vecMulVec u u ∂ω)) ⬝ᵥ y at ht
  rw [hd, vecMul_smul, vecMul_one, smul_dotProduct] at ht
  simpa only [vecMul_vecMulVec, smul_dotProduct, smul_eq_mul] using ht

/-- Pull the coordinate vectors back through the linear isometry and
evaluate the original second moment on their preimages. -/
theorem map_moment (R : Point 2 → Point 2) (hR : Continuous R)
    (hadd : ∀ x y, R (x + y) = R x + R y)
    (hsmul : ∀ c : ℝ, ∀ x, R (c • x) = c • R x)
    (hrad : ∀ x, radius (R x) = radius x)
    (ω : Measure (Point 2)) (hω : IsProbabilityMeasure ω)
    (hu : ∀ᵐ u ∂ω, radius u = 1)
    (hm : ∀ i j : Fin 3, (∫ u, u i * u j ∂ω) = if i = j then (1 : ℝ) / 3 else 0)
    (i j : Fin 3) :
    (∫ u, u i * u j ∂(ω.map R)) = if i = j then (1 : ℝ) / 3 else 0 := by
  let : IsProbabilityMeasure ω := hω
  have hsq (x : Point 2) : R x ⬝ᵥ R x = x ⬝ᵥ x := by
    rw [← radius_sq_eq_dotProduct, hrad, radius_sq_eq_dotProduct]
  have hdot (x y : Point 2) : R x ⬝ᵥ R y = x ⬝ᵥ y := by
    have he := hsq (x + y)
    rw [hadd, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hsq x, hsq y, dotProduct_comm (R y) (R x),
      dotProduct_comm y x] at he
    linarith only [he]
  let L : Point 2 →ₗ[ℝ] Point 2 := { toFun := R, map_add' := hadd, map_smul' := hsmul }
  have hinj : Function.Injective L := by
    intro x y hxy
    change R x = R y at hxy
    funext k
    have he := hdot x (Pi.single k 1)
    rw [hxy, hdot, dotProduct_single_one, dotProduct_single_one] at he
    exact he.symm
  have hon : Function.Surjective R := LinearMap.surjective_of_injective hinj
  obtain ⟨x,hx⟩ := hon (Pi.single i 1)
  obtain ⟨y,hy⟩ := hon (Pi.single j 1)
  have hc : Continuous (fun u : Point 2 => u i * u j) :=
    (continuous_apply i).mul (continuous_apply j)
  rw [integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable]
  calc
    _ = ∫ u, (x ⬝ᵥ u) * (u ⬝ᵥ y) ∂ω := by
      apply integral_congr_ae
      filter_upwards with u
      rw [← hdot x u, ← hdot u y, hx, hy, single_one_dotProduct, dotProduct_single_one]
    _ = _ := by
      rw [moment_bilinear hu hm, ← hdot x y, hx, hy, single_one_dotProduct]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]

#check @map_moment
#print axioms map_moment

end StressTensor.IsingIII.OPE.Buffered.Observation
