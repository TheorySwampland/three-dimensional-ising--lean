module

public import StressTensor.IsingIII.Deformation.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The inverse determinant never vanishes, so its absolute value is
smooth. The transformed test has compact support even for unbounded
weights and changes of coordinates. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Change

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable (F : Change)

private theorem inverse_det_smooth :
    ContDiff ℝ ∞ (fun y => (fderiv ℝ F.φ.symm y).det) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F.φ.symm) := F.inverse.fderiv_right (by simp)
  have entry (i j : Fin 3) :
      ContDiff ℝ ∞ (fun y => fderiv ℝ F.φ.symm y (Pi.single j 1) i) :=
    (contDiff_apply ℝ _ i).comp (hd.clm_apply contDiff_const)
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply',
    LinearMap.toMatrix'_apply]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => entry (σ i) i)

theorem weight_smooth : ContDiff ℝ ∞ F.weight :=
  (F.amplitude.comp F.inverse).mul (F.inverse_det_smooth.abs F.inverse_det_ne)

/-- Compact support of the input is enough to obtain a Schwartz test
after the change, with no global growth restriction on the weight. -/
theorem exists_pull {f : RealTest} (hf : HasCompactSupport ⇑f) :
    ∃ g : RealTest, F.Pulls f g := by
  have hc : HasCompactSupport (fun y => F.weight y * f (F.φ.symm y)) :=
    (hf.comp_homeomorph F.φ.symm).mul_left
  have hd := F.weight_smooth.mul ((f.smooth ⊤).comp F.inverse)
  exact ⟨hc.toSchwartzMap hd, fun _ => rfl⟩

end StressTensor.IsingIII.Deformation.Change
