module

public import StressTensor.IsingIII.TTT.BasisKernel.Basic
public import StressTensor.Conservation.Inversion.Covariance
import Mathlib.Data.Matrix.Basis

/-! Kelvin transport of a local divergence identity for a stress tested
by arbitrary matrices. The other insertions contribute a fixed scalar
factor and are held constant throughout the differentiation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation.Inversion
open scoped Topology

private theorem entry (Q : Tensor) (d b i j : Fin 3) :
    transform Q (single d b 1) i j = Q i d * Q j b := by
  rw [transform, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, mulVec_single_one, mulVec_single_one, vecMulVec_apply]
  rfl

private theorem pullback_test {z : Point 2} (hz : z ≠ 0) (G : Point 2 → Tensor →ₗ[ℝ] ℝ)
    (d b : Fin 3) :
    pullback (fun i j u => G u (single i j 1)) d b z =
      sqLength z ^ 2 * G (Kelvin.inv z) (transform (inversionMatrix z) (single d b 1)) := by
  rw [matrix_eq_sum_single (transform (inversionMatrix z) (single d b 1))]
  simp only [pullback, contraction, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h (a : ℝ) : single i j a = a • (single i j 1 : Tensor) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [frame_eq z hz, frame_eq z hz, entry,
    h (inversionMatrix z i d * inversionMatrix z j b), map_smul, smul_eq_mul]
  ring

/-- A dimension-three Kelvin transform inherits conservation from its
symmetric traceless source. Only the germ of the identity at x is needed. -/
theorem kelvin_div {x : Point 2} (hx : x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    {F : Point 2 → Tensor → ℝ} {G : Point 2 → Tensor →ₗ[ℝ] ℝ}
    (hf : ∀ B, DifferentiableAt ℝ (fun z => F z B) x)
    (hg : ∀ B, DifferentiableAt ℝ (fun z => G z B) (Kelvin.inv x))
    (hs : ∀ B : Tensor, G (Kelvin.inv x) B.transpose = G (Kelvin.inv x) B)
    (ht : G (Kelvin.inv x) 1 = 0)
    (he : ∀ᶠ z in 𝓝 x, ∀ B, F z B =
      c * G (Kelvin.inv z) (transform (inversionMatrix z) B) / radius z ^ 6)
    (hz : ∀ b, (∑ d : Fin 3, fderiv ℝ (fun z => G z (single d b 1))
      (Kelvin.inv x) (Pi.single d 1)) = 0) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => F z (single d b 1)) x (Pi.single d 1)) = 0 := by
  refine divergence_zero (F := fun i j z => F z (single i j 1))
    (G := fun i j z => G z (single i j 1)) hx (inv_ne_zero hc)
    (fun i j => hf _) (fun i j => hg _) ?_ ?_ ?_ hz b
  · intro i j
    simpa only [transpose_single] using (hs (single i j 1)).symm
  · rw [← map_sum, sum_single_one, ht]
  · intro d a
    filter_upwards [eventually_ne_nhds hx, he] with z hn h
    rw [pullback_test hn G, h, ← radius_sq]
    have hr := radius_pos_of_ne _ hn
    field_simp

end StressTensor.IsingIII.TTT.BasisKernel
end
