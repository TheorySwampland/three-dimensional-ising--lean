module

public import StressTensor.IsingIII.TTT.Ward.Trace
public import StressTensor.IsingIII.TTT.Ward.Far
public import StressTensor.IsingIII.TTT.Ward.Window

/-! At inverse distance zero the angular trace is constant, leaving
only the signed radial integral of the cutoff derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

open UniqueCFT
open StressTensor.ThreePoint (scaled_radius)

variable {K : Kernel} {u n : Point 2} {r : ℝ}

private theorem radial_neg (u : Point 2) : radius (-u) = radius u := by
  simpa only [zero_sub, sub_zero] using radius_rev 0 u

private theorem angular_scale (h : IsAdmissible K) (hn : n ≠ 0) (hr : 0 < r)
    (A B C : Tensor) : angular K (r • n) A B C = angular K n A B C := by
  have ht : n ≠ (2 : ℝ) • n := by
    rw [two_smul]
    exact fun he => hn (add_left_cancel ((add_zero n).trans he)).symm
  have he := pair_similarity h hn (smul_ne_zero two_ne_zero hn) ht (Q := 1) (by simp) hr A B C
  rw [one_mulVec, one_mulVec, smul_comm r (2 : ℝ), transform_id, transform_id, transform_id] at he
  exact he

private theorem angular_smul (K : Kernel) (n : Point 2) (c : ℝ) (A B C : Tensor) :
    angular K n (c • A) B C = c * angular K n A B C := by
  have hm (x : Config 2 3) (P R : Tensor) :
      K x ![c • P, R, C] = c * K x ![P, R, C] := by
    have he := (K x).map_update_smul ![P, R, C] 0 c P
    rw [update_first, update_first, RingHom.id_apply, smul_eq_mul] at he
    exact he
  rw [angular, pair, reduced, transform_smul, hm, angular, pair, reduced, mul_left_comm]

private def direction (u : Point 2) : Point 2 := (radius u)⁻¹ • (-u)

private theorem direction_radius (hu : u ≠ 0) : radius (direction u) = 1 := by
  have hp := radius_pos_of_ne _ hu
  rw [direction, scaled_radius (inv_pos.mpr hp), radial_neg, inv_mul_cancel₀ hp.ne']

private theorem radial_test (hu : u ≠ 0) (χ : ℝ → ℝ) :
    transform (inversionMatrix u) (Charge.shell χ u) =
      (2 * deriv χ (radius u ^ 2) * radius u ^ 2) • vecMulVec (direction u) (direction u) := by
  have hp := (radius_pos_of_ne _ hu).ne'
  have he : (inversionMatrix u).mulVec u = -u := by
    rw [reflection_apply, ← radius_sq_eq_dotProduct, div_mul_cancel₀ _ (pow_ne_zero _ hp), two_smul]
    abel
  rw [Charge.shell, transform_smul, transform_dyad, he, direction, smul_vecMulVec, vecMulVec_smul,
    smul_smul, smul_smul]
  congr 1
  field_simp

private theorem far_shell (h : IsAdmissible K) (hu : u ≠ 0) (χ : ℝ → ℝ) (B : Tensor) :
    far K 0 u (Charge.shell χ u) B =
      (2 * deriv χ (radius u ^ 2) / radius u) *
        (angular K (direction u) (vecMulVec (direction u) (direction u)) B B /
          (4 * Real.pi) ^ 3) := by
  have hp := radius_pos_of_ne _ hu
  have hn : direction u ≠ 0 := smul_ne_zero (inv_ne_zero hp.ne') (neg_ne_zero.mpr hu)
  have he : -Kelvin.inv u = (radius u)⁻¹ • direction u := by
    rw [Kelvin.inv, direction, smul_smul, ← sq, inv_pow, smul_neg]
  rw [far, zero_smul, zero_sub, zero_smul, zero_sub, radial_neg, pole_radius,
    one_mul, he, radial_test hu, angular_scale h hn (inv_pos.mpr hp), angular_smul]
  field_simp

/-- Summation over the trace-free test space is performed before the
spatial integral. Hence the remaining integrand is genuinely radial. -/
theorem far_trace (h : IsAdmissible K) (χ : ℝ → ℝ) (u : Point 2) :
    (∑ i : Fin 3, ∑ j : Fin 3, far K 0 u (Charge.shell χ u) (unitTest i j)) =
      (2 * deriv χ (radius u ^ 2) / radius u) *
        (4 / 9 * (alpha K + 15 * gamma K) / (4 * Real.pi) ^ 3) := by
  by_cases hu : u = 0
  · simp [hu, far, radius]
  simp only [far_shell h hu, ← Finset.mul_sum, ← Finset.sum_div, angular_trace h (direction_radius hu)]

end StressTensor.IsingIII.TTT.Ward
end
