module

public import StressTensor.Conservation.Cancellation
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Conservation for the primary two-stress kernel. Both arbitrary
polarizations and arbitrary separated points are allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open StressTensor.TwoPoint (coefficient)
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {x y : Point 2}

private theorem kernel_factor (C : ℝ) (r : Point 2) (B : Tensor) (d b : Fin 3) :
    C / radius r ^ 6 * transform (inversionMatrix r) B d b =
      ∑ i, ∑ j, B i j * (C / radius r ^ 6 * (inversionMatrix r d i * inversionMatrix r b j)) := by
  simp only [transform, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem derivative_factor {r : Point 2} (hr : r ≠ 0) (C : ℝ) (B : Tensor) (d b : Fin 3) :
    HasDerivAt (fun t => C / radius (relative r d t) ^ 6 *
      transform (inversionMatrix (relative r d t)) B d b)
      (2 * C / radius r ^ 8 * (∑ i, ∑ j, B i j * ttSlope r d b i j)) 0 := by
  simp_rw [kernel_factor]
  simp only [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  rw [mul_left_comm]
  exact (relative_factor hr d b i j C).const_mul (B i j)

private theorem differentiable_factor (hxy : x ≠ y) (C : ℝ) (B : Tensor) (d b : Fin 3) :
    DifferentiableAt ℝ (fun u : Point 2 =>
      C / radius (y-u) ^ 6 * transform (inversionMatrix (y-u)) B d b) x := by
  have hr := (radius_pos_of_ne _ (sub_ne_zero.mpr (Ne.symm hxy))).ne'
  have hsq : DifferentiableAt ℝ (fun u : Point 2 => radius (y-u) ^ 2) x := by
    simp only [radius_sq_eq_dotProduct, dotProduct]
    fun_prop
  have h6 : DifferentiableAt ℝ (fun u : Point 2 => radius (y-u) ^ 6) x := by
    simpa only [← pow_mul, show 2 * 3 = 6 from rfl] using hsq.fun_pow 3
  have hR (i j : Fin 3) : DifferentiableAt ℝ (fun u : Point 2 => inversionMatrix (y-u) i j) x := by
    simp only [inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      div_eq_mul_inv]
    have hinv := hsq.inv (by exact pow_ne_zero 2 hr)
    fun_prop (disch := exact pow_ne_zero 2 hr)
  simp only [transform, Matrix.mul_apply, transpose_apply, div_eq_mul_inv]
  have hinv := h6.inv (by exact pow_ne_zero 6 hr)
  fun_prop (disch := exact pow_ne_zero 6 hr)

theorem component_derivative (hp : IsPrimary Δ K) (ht : IsSymmetricTraceless K)
    (hxy : x ≠ y) (B : Tensor) (d b : Fin 3) :
    fderiv ℝ (fun u : Point 2 => K 2 0 ![u,y] Fin.elim0 ![Matrix.single d b 1, B])
      x (Pi.single d 1) =
        2 * coefficient K / radius (y-x) ^ 8 *
          (∑ i, ∑ j, stf B i j * ttSlope (y-x) d b i j) := by
  have he : (fun u : Point 2 => K 2 0 ![u,y] Fin.elim0 ![Matrix.single d b 1, B]) =ᶠ[𝓝 x]
      (fun u => coefficient K / radius (y-u) ^ 6 *
        transform (inversionMatrix (y-u)) (stf B) d b) :=
    (continuousAt_id.eventually_ne hxy).mono fun _ h => pair_component hp ht h B d b
  rw [he.fderiv_eq]
  have hd := differentiable_factor hxy (coefficient K) (stf B) d b
  apply (hd.hasFDerivAt.hasLineDerivAt (Pi.single d 1)).unique
  unfold HasLineDerivAt
  simpa only [relative, sub_add_eq_sub_sub] using
    derivative_factor (sub_ne_zero.mpr (Ne.symm hxy)) (coefficient K) (stf B) d b

/-- The divergence vanishes by symmetry and trace cancellation. No
regularity hypothesis is needed beyond what the explicit TT law gives. -/
theorem tt_transverse (hp : IsPrimary Δ K) (ht : IsSymmetricTraceless K) :
    IsTTTransverse K := by
  intro x y hxy B b
  simp_rw [component_derivative hp ht hxy]
  rw [← Finset.mul_sum, slope_cancel (sub_ne_zero.mpr (Ne.symm hxy)) b
    (stf_symm B) (stf_trace B), mul_zero]

end StressTensor.Conservation
end
