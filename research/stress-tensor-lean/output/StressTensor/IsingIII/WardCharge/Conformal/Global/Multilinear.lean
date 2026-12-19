module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Basis

/-! Differentiation with simultaneously varying positions and polarizations.
A finite matrix expansion allows us to use smoothness for each fixed
polarization tuple separately. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {k : ℕ}

private abbrev Moment (k : ℕ) :=
  MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ

private abbrev Label (k : ℕ) := Fin k → Fin 3 × Fin 3

private def unitTuple (r : Label k) (i : Fin k) : Tensor :=
  Matrix.single (r i).1 (r i).2 1

private def coefficient (A : Fin k → Tensor) (r : Label k) : ℝ :=
  ∏ i, A i (r i).1 (r i).2

private theorem expand_tuple (F : Moment k) (A : Fin k → Tensor) :
    F A = ∑ r : Label k, coefficient A r * F (unitTuple r) := by
  let H (i : Fin k) (a : Fin 3 × Fin 3) : Tensor := A i a.1 a.2 • Matrix.single a.1 a.2 1
  have he : (fun i => ∑ a, H i a) = A := by
    funext i
    rw [Fintype.sum_prod_type]
    simp only [H, Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single _).symm
  have h := F.map_sum (α := fun _ => Fin 3 × Fin 3) H
  rw [he] at h
  refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
  exact F.map_smul_univ (fun i => A i (r i).1 (r i).2) (unitTuple r)

private theorem coefficient_update (A B : Fin k → Tensor) (r : Label k) (i : Fin k) :
    coefficient (Function.update A i (B i)) r =
      (∏ j ∈ Finset.univ.erase i, A j (r j).1 (r j).2) * B i (r i).1 (r i).2 := by
  have he : (fun j => Function.update A i (B i) j (r j).1 (r j).2) =
      Function.update (fun j => A j (r j).1 (r j).2) i (B i (r i).1 (r i).2) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [coefficient, he, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase, mul_comm]

private theorem coefficient_derivative {A : ℝ → Fin k → Tensor} {B : Fin k → Tensor}
    (hA : ∀ i a b, HasDerivAt (fun t => A t i a b) (B i a b) 0) (r : Label k) :
    HasDerivAt (fun t => coefficient (A t) r)
      (∑ i, coefficient (Function.update (A 0) i (B i)) r) 0 := by
  simp only [coefficient_update]
  exact HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => hA i (r i).1 (r i).2)

/-- The derivative of the correlation with moving frames is the
fixed-frame derivative plus a single replacement at each stress slot. -/
theorem hasDerivAt_moving_tensor
    {F : ℝ → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ}
    {D : (Fin k → Tensor) → ℝ} {A : ℝ → Fin k → Tensor} {B : Fin k → Tensor}
    (hF : ∀ C, HasDerivAt (fun t => F t C) (D C) 0)
    (hA : ∀ i a b, HasDerivAt (fun t => A t i a b) (B i a b) 0) :
    HasDerivAt (fun t => F t (A t))
      (D (A 0) + ∑ i, F 0 (Function.update (A 0) i (B i))) 0 := by
  have h₀ := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
    (hF (unitTuple r)).const_mul (coefficient (A 0) r)
  have hd := (hF (A 0)).unique (h₀.congr_of_eventuallyEq
    (Eventually.of_forall fun t => expand_tuple (F t) (A 0)))
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
    (coefficient_derivative hA r).fun_mul (hF (unitTuple r))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    expand_tuple (F t) (A t))).congr_deriv ?_
  rw [hd, Finset.sum_add_distrib, add_comm]
  simp only [Finset.sum_mul, expand_tuple (F 0) (Function.update _ _ _)]
  exact congrArg (_ + ·) (Finset.sum_comm)

end StressTensor.IsingIII.WardCharge.Conformal
end
