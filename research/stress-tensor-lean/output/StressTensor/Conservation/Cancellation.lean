module

public import StressTensor.Conservation.Differential

/-! Summing the coordinate derivatives of a reflected dyad leaves just
a skew tensor and a trace multiple. Both pair to zero against stf B. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

variable {r : Point 2}

private theorem radial_sum (hr : r ≠ 0) (i : Fin 3) :
    (∑ d, r d * inversionMatrix r d i) = -r i := by
  change (r ᵥ* inversionMatrix r) i = _
  rw [← mulVec_transpose, reflection_symm, reflection_apply, ← radius_sq_eq_dotProduct,
    div_mul_cancel₀ _ (pow_ne_zero 2 (radius_pos_of_ne r hr).ne')]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem column_sum (hr : r ≠ 0) (i j : Fin 3) :
    (∑ d, inversionMatrix r d i * inversionMatrix r d j) = (1 : Tensor) i j := by
  exact congrArg (fun M : Tensor => M i j) (reflection_orthogonal hr)

theorem slope_sum (hr : r ≠ 0) (b i j : Fin 3) :
    (∑ d, ttSlope r d b i j) =
      -r i * inversionMatrix r b j + inversionMatrix r b i * r j +
        (1 : Tensor) i j * r b := by
  have hs : (∑ d, inversionMatrix r d i * (1 : Tensor) b d) = inversionMatrix r b i := by
    simp [Matrix.one_apply]
  simp only [ttSlope, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    radial_sum hr, column_sum hr, hs]
  push_cast
  ring

theorem slope_cancel (hr : r ≠ 0) (b : Fin 3) {B : Tensor} (hB : B.IsSymm) (ht : B.trace = 0) :
    (∑ d, ∑ i, ∑ j, B i j * ttSlope r d b i j) = 0 := by
  have hskew :
      (∑ i, ∑ j, B i j * (-r i * inversionMatrix r b j)) =
        -(∑ i, ∑ j, B i j * (inversionMatrix r b i * r j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB.apply j i]
    ring
  have htrace : (∑ i, ∑ j, B i j * ((1 : Tensor) i j * r b)) = 0 := by
    calc
      _ = B.trace * r b := by simp [Matrix.one_apply, Matrix.trace, ite_mul, Finset.sum_mul]
      _ = 0 := by rw [ht, zero_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ j, B i j * (∑ d, ttSlope r d b i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by
      simp only [slope_sum hr, mul_add, Finset.sum_add_distrib, hskew, htrace, neg_add_cancel, add_zero]

end StressTensor.Conservation
end
