module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Orientation.Central
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The matrix action on all Cartesian slots is contravariant in the
array: each input basis axis is expanded in the transformed frame.
Matrix composition contracts the intermediate indices independently. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd

namespace Frame

variable {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Apply the same matrix to each input polarization of the array. -/
def act (A : Tensor) (J : Rank.Index m → E) (z : Rank.Index m) : E :=
  ∑ w, (∏ k, A (w k) (z k)) • J w

theorem act_one (J : Rank.Index m → E) : act 1 J = J := by
  funext z
  unfold act
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp
  intro w _ hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  rw [Finset.prod_eq_zero (f := fun l => (1 : Tensor) (w l) (z l)) (Finset.mem_univ k)
    (by simp [hk]), zero_smul]

theorem act_mul (A B : Tensor) (J : Rank.Index m → E) :
    act B (act A J) = act (A * B) J := by
  funext z
  simp only [act, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Fintype.prod_sum (κ := fun _ : Fin m => Fin 3),
    Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem act_injective {Q : Tensor} (hQ : Q.transpose * Q = 1) :
    Function.Injective (act (m := m) (E := E) Q) := by
  intro J L he
  have hh := congrArg (act Q.transpose) he
  rwa [act_mul, act_mul, mul_eq_one_symm hQ, act_one, act_one] at hh

theorem act_rotation (i j : Fin 3) (t : ℝ) (J : Rank.Index m → E) :
    act (Primary.Frame.rotation i j t) J = Rank.rotate i j t J := by
  funext z
  simp only [act, Rank.rotate, ← Primary.Frame.rotation_apply, axis, Matrix.mulVec_single_one]
  rfl

theorem act_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →ₗᵢ[ℝ] V) (A : Tensor) (J : Rank.Index m → V) (z : Rank.Index m) :
    L (act A J z) = act A (fun w => L (J w)) z := by
  simp only [act, map_sum, map_smul]

end Frame

end StressTensor.IsingIII.EvenCurrent
end
