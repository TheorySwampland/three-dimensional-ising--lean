module

public import StressTensor.IsingIII.Deformation.Variation.Basic
import StressTensor.Charge.Window.Test
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! The local group law implies a cocycle for the magnetic density.
Expanding the divergence isolates transport by the inverse velocity
and the scalar contribution of the density. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Motion

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Strain (velocity)
open scoped Topology ContDiff

variable {v : Fin 3 → RealTest} (B : Motion v)

/-- Compose the differentials before taking their absolute determinants. -/
theorem jac_add {t : ℝ} (ht : |t| < B.r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, B.jac (t + s) x = B.jac s x * B.jac t (B.φ s x) := by
  filter_upwards [B.add t ht] with s hs x
  have he : (B.φ (t + s) : Point 2 → Point 2) = B.φ t ∘ B.φ s := funext hs
  unfold jac
  rw [he, fderiv_comp x ((B.smooth_time t).differentiable (by simp) _)
    ((B.smooth_time s).differentiable (by simp) _), mul_comm, ← abs_mul]
  exact congrArg abs (LinearMap.det_comp (fderiv ℝ (B.φ t) (B.φ s x)).toLinearMap
    (fderiv ℝ (B.φ s) x).toLinearMap)

theorem weight_add (Δ : ℝ) {t : ℝ} (ht : |t| < B.r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      B.weight Δ (t + s) x = B.weight Δ s x * B.weight Δ t (B.φ s x) := by
  filter_upwards [B.jac_add ht] with s hs x
  unfold weight
  rw [hs]
  exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)

/-- The contribution from the Jacobian is needed for compressible velocities. -/
theorem ward_formula (Δ : ℝ) (v : Fin 3 → RealTest) (g : RealTest) (x : Point 2) :
    wardTest Δ v g x =
      -(1 - Δ / 3) * divergence v x * g x + fderiv ℝ g x (-velocity v x) := by
  have hv : ∑ i : Fin 3, v i x • (Pi.single i 1 : Point 2) = velocity v x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact Finset.univ_sum_single (velocity v x)
  have hd : ∑ i : Fin 3, v i x * fderiv ℝ g x (Pi.single i 1) =
      fderiv ℝ g x (velocity v x) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ g x) hv
  have hp (i : Fin 3) : fderiv ℝ (fun y => v i y * g y) x (Pi.single i 1) =
      v i x * fderiv ℝ g x (Pi.single i 1) + partialTest i (v i) x * g x := by
    rw [((v i).differentiable x).hasFDerivAt.fun_mul (g.differentiable x).hasFDerivAt
      |>.fderiv, Ward.partial_apply]
    simp [mul_comm]
  rw [Charge.Window.ward_apply, map_neg]
  simp only [hp, Finset.sum_add_distrib, hd, ← Finset.sum_mul, divergence, sum_apply]
  ring

end StressTensor.IsingIII.Deformation.Variation.Motion
