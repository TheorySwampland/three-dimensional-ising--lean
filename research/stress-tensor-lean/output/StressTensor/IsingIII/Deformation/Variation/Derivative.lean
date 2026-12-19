module

public import StressTensor.IsingIII.Deformation.Variation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The joint differential of a smooth motion controls the spatial
differential of every slice. Symmetry of the second differential
interchanges the spatial and time derivatives at zero. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Motion

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {v : Fin 3 → RealTest} (B : Motion v)

private def joint (z : ℝ × Point 2) : Point 2 := B.φ z.1 z.2

private theorem slice (t : ℝ) (x : Point 2) :
    fderiv ℝ (B.φ t) x =
      (fderiv ℝ B.joint (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ (Point 2)) :=
  ((B.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

theorem deriv_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × Point 2 => fderiv ℝ (B.φ z.1) z.2) := by
  simp_rw [B.slice]
  exact (B.smooth.fderiv_right (by simp)).clm_comp contDiff_const

theorem deriv_zero (x : Point 2) : fderiv ℝ (B.φ 0) x = ContinuousLinearMap.id ℝ (Point 2) := by
  rw [show ⇑(B.φ 0) = id from funext B.zero, fderiv_id]

private theorem time_zero :
    (fun y => fderiv ℝ B.joint (0,y) (1,0)) = -Strain.velocity v := by
  funext y
  have ht := (B.smooth.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 y))
  exact ht.unique (B.tangent y)

/-- The spatial derivative evolves initially by the negative velocity
gradient, in the same inverse-motion convention as the tests. -/
theorem tangent_deriv (x e : Point 2) :
    HasDerivAt (fun t => fderiv ℝ (B.φ t) x e) (-(fderiv ℝ (Strain.velocity v) x e)) 0 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ B.joint) := B.smooth.fderiv_right (by simp)
  have hg := (hd.differentiable (by simp) (0,x)).hasFDerivAt
  have ht := hg.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 x))
  have hx := (hg.comp x (hasFDerivAt_prodMk_right (0:ℝ) x)).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : Point 2)) x)
  have he : fderiv ℝ (fderiv ℝ B.joint) (0,x) (0,e) (1,0) =
      -(fderiv ℝ (Strain.velocity v) x e) := by
    have h := DFunLike.congr_fun hx.fderiv e
    simp only [Function.comp_def, B.time_zero, fderiv_neg, neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply] at h
    exact h.symm
  simp_rw [B.slice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine (ht.clm_apply (hasDerivAt_const 0 (0, e))).congr_deriv ?_
  rw [map_zero, add_zero, ← he]
  exact B.smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end StressTensor.IsingIII.Deformation.Variation.Motion
