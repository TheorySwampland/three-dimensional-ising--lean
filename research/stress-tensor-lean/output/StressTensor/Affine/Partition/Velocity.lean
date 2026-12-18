module

public import StressTensor.Affine.Partition.Weight
public import StressTensor.Affine.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coordinate bounds for a lattice affine velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {A : Tensor} {B : ℝ}

theorem tensor_bound (A : Tensor) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d k, |A d k| ≤ B := by
  refine ⟨∑ d, ∑ k, |A d k|, Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro d k
  refine (Finset.single_le_sum (f := fun k => |A d k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)).trans ?_
  exact Finset.single_le_sum (f := fun d => ∑ k, |A d k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ d)

theorem velocity_bound (hB : ∀ d k, |A d k| ≤ B) (o i : Site) (d : Fin 3) :
    |velocity A o i d| ≤ 3*B*latticeRadius (i-o) := by
  unfold velocity Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 3, B*(latticeRadius (i-o):ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, latticePoint, one_mul, Pi.sub_apply, Int.cast_sub]
      exact mul_le_mul (hB d k) (coord_le i o k) (abs_nonneg _) ((abs_nonneg _).trans (hB d k))
    _ = _ := by simp [Finset.sum_const, mul_assoc]

theorem velocity_lipschitz (hB : ∀ d k, |A d k| ≤ B) (o i j : Site) (d : Fin 3) :
    |velocity A o i d - velocity A o j d| ≤ 3*B*latticeRadius (i-j) := by
  have he := congrFun (congrFun (velocity_shift A j o) i) d
  simp only [Pi.add_apply] at he
  rw [he, add_sub_cancel_right]
  exact velocity_bound hB j i d

theorem velocity_local (hb : 0 ≤ B) (hB : ∀ d k, |A d k| ≤ B)
    {s M : ℝ} (hs : 0 ≤ s) (hM : 1 ≤ M) (o : Site) :
    (∀ i, (latticeRadius (i-o):ℝ) ≤ (M+1)*s → ∀ d, |velocity A o i d| ≤ (6*B*M)*s) ∧
    (∀ i j, ∀ d, |velocity A o i d - velocity A o j d| ≤ (6*B*M)*latticeRadius (i-j)) := by
  constructor
  · intro i hi d
    have h' := hi.trans (mul_le_mul_of_nonneg_right
      (show M+1 ≤ 2*M by linarith) hs)
    exact (velocity_bound hB o i d).trans
      ((mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 3*B)).trans_eq (by ring))
  intro i j d
  refine (velocity_lipschitz hB o i j d).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hM hb]

end StressTensor.Affine.Partition
end
