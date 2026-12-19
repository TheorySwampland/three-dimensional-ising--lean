module

public import StressTensor.IsingIII.TTT.Wick.Scalar.Linear
public import StressTensor.IsingIII.TTT.Wick.Scalar.Vertex

/-! Writing the scalar vertex as a matrix turns the two half-edge
actions into a congruence. Its weight is exactly the square of the
inverse length scale. -/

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

abbrev Blocks := Matrix Port Port ℝ

def matrix (D : Frame) : Blocks := Matrix.of (entry D)

def stress (A : Tensor) : Blocks :=
  Matrix.of fun b a => bilinear A (Pi.single a 1) (Pi.single b 1)

def propagatorMatrix (x y : Point 2) : Blocks := Matrix.of (line x y)

private def evalMap (A : Tensor) : (Port → Port → ℝ) →ₗ[ℝ] ℝ where
  toFun := vertex A
  map_add' f g := by
    simp only [vertex, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  map_smul' c f := by
    simp only [vertex, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem vertex_expand (A : Tensor) (f : Port → Port → ℝ) :
    vertex A f = ∑ b, ∑ a, stress A b a * f a b := by
  let E (b a : Port) : Port → Port → ℝ := fun i j =>
    (Pi.single a 1 : Data) i * (Pi.single b 1 : Data) j
  have hf : f = ∑ b, ∑ a, f a b • E b a := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha.symm, zero_mul, mul_zero]
    · simp
    · intro b _ hb
      simp only [Pi.single_eq_of_ne hb.symm, mul_zero, Finset.sum_const_zero]
    · simp
  have he := congrArg (evalMap A) hf
  simp only [map_sum, map_smul, smul_eq_mul] at he
  refine he.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_)
  rw [mul_comm]
  rfl

theorem matrix_pull (D E : Frame) (L : Port → Port → ℝ) :
    Matrix.of (pull D E L) = matrix D * Matrix.of L * (matrix E).transpose := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, matrix, pull_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem stress_transform {D : Frame} (hQ : D.Q.transpose * D.Q = 1) (A : Tensor) :
    (matrix D).transpose * stress (transform D.Q A) * matrix D = D.scale ^ 2 • stress A := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]
  change _ = D.scale ^ 2 * bilinear A (Pi.single j 1) (Pi.single i 1)
  rw [← bilinear_act hQ]
  conv => rhs; rw [bilinear, vertex_expand]
  simp only [Matrix.mul_apply, transpose_apply, matrix, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold entry
  ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
