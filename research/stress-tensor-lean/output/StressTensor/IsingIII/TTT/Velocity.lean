module

public import StressTensor.IsingIII.TTT.Track
public import StressTensor.Conservation.Differential

/-! The midpoint path differentiates to twice the generator in the
longitudinal-coordinate plane. The right end uses the opposite generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open StressTensor.Conservation (relative relative_reflection)
open StressTensor.TwoPoint (reflection_sq)

def generator (d : Fin 3) : Tensor :=
  (2 : ℝ) • (single 2 d 1 - single d 2 1)

theorem generator_skew (d : Fin 3) : (generator d).transpose = -generator d := by
  rw [generator, transpose_smul, transpose_sub, transpose_single, transpose_single,
    ← smul_neg, neg_sub]

/-- The derivative of a transported endpoint polarization. -/
def velocity (d : Fin 3) (A : Tensor) : Tensor :=
  generator d * A + A * (generator d).transpose

private theorem spin_eq (d : Fin 3) (t : ℝ) :
    spin d t = inversionMatrix (relative pole d t) * inversionMatrix pole := by
  rw [spin, relative, ← neg_sub pole, ← neg_one_smul ℝ, reflection_scale (by norm_num : (-1 : ℝ) ≠ 0)]

@[simp] theorem spin_zero (d : Fin 3) : spin d 0 = 1 := by
  rw [spin_eq, Conservation.relative_zero, reflection_sq pole_ne]

theorem spin_derivative (d i j : Fin 3) :
    HasDerivAt (fun t => spin d t i j) (generator d i j) 0 := by
  have he (t : ℝ) :
      spin d t i j = inversionMatrix (relative pole d t) i j * (![1, 1, -1] : Fin 3 → ℝ) j := by
    rw [spin_eq, pole_reflection, mul_diagonal]
  simp_rw [he]
  apply ((relative_reflection pole_ne d i j).mul_const _).congr_deriv
  rw [pole_radius, pole_reflection]
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    norm_num [pole, generator, Matrix.one_apply, diagonal_apply, Pi.single_apply, single_apply]

private theorem transform_derivative {Q : ℝ → Tensor} {D : Tensor}
    (h₀ : Q 0 = 1) (hQ : ∀ i j, HasDerivAt (fun t => Q t i j) (D i j) 0)
    (A : Tensor) (i j : Fin 3) :
    HasDerivAt (fun t => transform (Q t) A i j) ((D * A + A * D.transpose) i j) 0 := by
  have ha (k : Fin 3) : HasDerivAt (fun t => (Q t * A) i k) ((D * A) i k) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hQ i l).mul_const (A l k)
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    fun k _ => (ha k).fun_mul (hQ j k)
  apply he.congr_deriv
  rw [h₀, one_mul, Finset.sum_add_distrib]
  change (D * A * (1 : Tensor).transpose) i j + (A * D.transpose) i j = _
  rw [transpose_one, Matrix.mul_one, Matrix.add_apply]

theorem left_derivative (d : Fin 3) (A : Tensor) (i j : Fin 3) :
    HasDerivAt (fun t => transform (spin d t) A i j) (velocity d A i j) 0 :=
  transform_derivative (spin_zero d) (spin_derivative d) A i j

theorem right_derivative (d : Fin 3) (C : Tensor) (i j : Fin 3) :
    HasDerivAt (fun t => transform (spin d t).transpose C i j) ((-velocity d C) i j) 0 := by
  have hd := transform_derivative (Q := fun t => (spin d t).transpose) (D := (generator d).transpose)
    (by rw [spin_zero, transpose_one]) (fun k l => spin_derivative d l k) C i j
  apply hd.congr_deriv
  rw [generator_skew, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, velocity, neg_add]

end StressTensor.IsingIII.TTT
end
