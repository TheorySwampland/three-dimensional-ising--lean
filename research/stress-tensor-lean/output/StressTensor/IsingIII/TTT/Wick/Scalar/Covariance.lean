module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Cycle
public import StressTensor.IsingIII.TTT.Wick.Scalar.Edge
import StressTensor.IsingIII.TTT.Wick.Transport.Pair

/-! Covariance of the scalar Wick contractions follows edge by edge.
Each improved vertex contributes the square of its derivative scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open UniqueCFT

private theorem propagator_pull {x y x' y' : Point 2} {D E : Frame} {c : ℝ}
    (h : line x' y' = c • pull D E (line x y)) :
    propagatorMatrix x' y' = c • (matrix D * propagatorMatrix x y * (matrix E).transpose) := by
  unfold propagatorMatrix
  rw [h, ← matrix_pull]
  rfl

theorem pair_transform {x y x' y' : Point 2} {D E : Frame} {c d : ℝ}
    (hD : D.Q.transpose * D.Q = 1) (hE : E.Q.transpose * E.Q = 1)
    (h : line x' y' = c • pull D E (line x y))
    (k : line y' x' = d • pull E D (line y x)) (A B : Tensor) :
    scalarPair x' y' (transform D.Q A) (transform E.Q B) =
      c * d * D.scale ^ 2 * E.scale ^ 2 * scalarPair x y A B := by
  rw [pair_trace, pair_trace, propagator_pull h, propagator_pull k]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [cycle_pair (M := Blocks) Matrix.trace Matrix.trace_mul_comm,
    stress_transform hD, stress_transform hE]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem triple_transform {x y z x' y' z' : Point 2} {D E F : Frame} {c d e : ℝ}
    (hD : D.Q.transpose * D.Q = 1) (hE : E.Q.transpose * E.Q = 1)
    (hF : F.Q.transpose * F.Q = 1)
    (h : line x' y' = c • pull D E (line x y))
    (k : line y' z' = d • pull E F (line y z))
    (l : line z' x' = e • pull F D (line z x)) (A B C : Tensor) :
    scalarTriple x' y' z' (transform D.Q A) (transform E.Q B) (transform F.Q C) =
      c * d * e * D.scale ^ 2 * E.scale ^ 2 * F.scale ^ 2 * scalarTriple x y z A B C := by
  rw [triple_trace, triple_trace, propagator_pull h, propagator_pull k, propagator_pull l]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [cycle_triangle (M := Blocks) Matrix.trace Matrix.trace_mul_comm,
    stress_transform hD, stress_transform hE, stress_transform hF]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem covariant : Covariant scalarPair scalarTriple := by
  constructor
  · intro n r hr v
    have hQ := mirror_orthogonal n
    have hD : (affine (inversionMatrix n) r).Q.transpose * (affine (inversionMatrix n) r).Q = 1 := hQ
    constructor
    · intro x y hxy A B
      refine (pair_transform hD hD (line_affine hQ hr v hxy) (line_affine hQ hr v hxy.symm)
        A B).trans ?_
      simp only [affine, div_eq_mul_inv, ← inv_pow]
      ring
    · intro x y z hxy hxz hyz A B C
      refine (triple_transform hD hD hD (line_affine hQ hr v hxy) (line_affine hQ hr v hyz)
        (line_affine hQ hr v hxz.symm) A B C).trans ?_
      simp only [affine, div_eq_mul_inv, ← inv_pow]
      ring
  · intro x y z hxy hxz hyz hx hy hz A B C
    have ho (u : Point 2) : (kelvin u).Q.transpose * (kelvin u).Q = 1 := mirror_orthogonal u
    refine (triple_transform (ho x) (ho y) (ho z)
      (line_kelvin hx hy hxy) (line_kelvin hy hz hyz) (line_kelvin hz hx hxz.symm) A B C).trans ?_
    simp only [kelvin]
    ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
