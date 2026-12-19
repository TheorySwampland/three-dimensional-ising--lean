module

public import StressTensor.IsingIII.Deformation.Variation.Basic
import StressTensor.IsingIII.Deformation.Variation.Derivative
import StressTensor.IsingIII.Deformation.Jacobian
import StressTensor.IsingIII.Strain.Rigidity
import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonzero compact velocity separates the speeds of two squared
lengths. The inverse map has reciprocal stretches along the normalized
images of these directions. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Strain (velocity)
open scoped Topology ContDiff
open UniqueCFT.Radial (axis radius_axis dot_axis radius_scale)

variable {v : Fin 3 → RealTest}

private theorem different_speeds (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ∃ p e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
      fderiv ℝ (velocity v) p e ⬝ᵥ e ≠ fderiv ℝ (velocity v) p f ⬝ᵥ f := by
  obtain ⟨p,e,he,hne⟩ := Strain.exists_slope hv hn
  by_contra! h
  have hdiag (i : Fin 3) : partialTest i (v i) p = fderiv ℝ (velocity v) p e ⬝ᵥ e := by
    rw [h p e (axis i) he (radius_axis i), dot_axis, Ward.partial_apply]
    unfold velocity
    rw [fderiv_pi (φ := fun k => (v k : Point 2 → ℝ)) (fun k => (v k).differentiable p)]
    rfl
  apply hne
  rw [Strain.slope, divergence, sum_apply, Fin.sum_univ_three, hdiag, hdiag, hdiag]
  ring

namespace Motion

variable (B : Motion v)

private theorem speed (p e : Point 2) :
    HasDerivAt (fun t => radius (fderiv ℝ (B.φ t) p e) ^ 2)
      (-2 * (fderiv ℝ (velocity v) p e ⬝ᵥ e)) 0 := by
  simp only [UniqueCFT.radius_sq_eq_dotProduct, dotProduct, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := hasDerivAt_pi.mp (B.tangent_deriv p e) i
  convert hd.fun_mul hd using 1
  rw [B.deriv_zero, ContinuousLinearMap.id_apply, Pi.neg_apply]
  ring

private theorem inverse_stretch (p e : Point 2) (he : radius e = 1) (t : ℝ) :
    ∃ u : Point 2, radius u = 1 ∧
      radius (fderiv ℝ (B.φ t).symm (B.φ t p) u) = (radius (fderiv ℝ (B.φ t) p e))⁻¹ := by
  let F : Change := ⟨B.φ t,fun _ => 1,B.smooth_time t,B.inverse t,contDiff_const,fun _ => one_pos⟩
  let z := fderiv ℝ (B.φ t) p e
  have hz : 0 < radius z := UniqueCFT.radius_pos_of_ne z (F.deriv_ne p he)
  have hi : fderiv ℝ (B.φ t).symm (B.φ t p) z = e := DFunLike.congr_fun (F.inverse_deriv p) e
  refine ⟨(radius z)⁻¹ • z, ?_, ?_⟩
  · rw [radius_scale (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  rw [map_smul, hi, radius_scale (inv_pos.mpr hz), he, mul_one]

/-- Each sufficiently small nonzero time detects anisotropy of the
coordinate change seen by the field, at the transported point. -/
theorem eventually_stretch (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ∃ p : Point 2, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
      radius (fderiv ℝ (B.φ t).symm (B.φ t p) e) ≠
        radius (fderiv ℝ (B.φ t).symm (B.φ t p) f) := by
  obtain ⟨p,e,f,he,hf,hne⟩ := different_speeds hv hn
  have hd := (B.speed p e).sub (B.speed p f)
  have hΔ := sub_ne_zero.mpr (mt (mul_left_cancel₀ (show (-2 : ℝ) ≠ 0 by norm_num)) hne)
  refine ⟨p, ?_⟩
  filter_upwards [hd.tendsto_slope_zero.eventually_ne hΔ] with t ht
  obtain ⟨u,hu,h₁⟩ := B.inverse_stretch p e he t
  obtain ⟨w,hw,h₂⟩ := B.inverse_stretch p f hf t
  refine ⟨u,w,hu,hw,?_⟩
  rw [h₁,h₂]
  intro h
  apply ht
  simp only [zero_add, Pi.sub_apply, B.deriv_zero, ContinuousLinearMap.id_apply,
    he, hf, inv_injective h, sub_self, smul_zero]

end Motion
end StressTensor.IsingIII.Deformation.Variation
