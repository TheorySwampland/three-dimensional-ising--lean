module

public import StressTensor.IsingIII.Collision.Operator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The final slot of a higher derivative is an ordinary directional
derivative. Two final slots commute by local second-order symmetry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Symmetry

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x : E}

/-- Pointwise derivative in a fixed real direction. -/
def along (d : E) (f : E → F) (x : E) := fderiv ℝ f x d

theorem along_smooth (hf : ContDiffAt ℝ ∞ f x) (d : E) :
    ContDiffAt ℝ ∞ (along d f) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem last_slot (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} (v : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) f x v =
      iteratedFDeriv ℝ n (along (v (Fin.last n)) f) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have he := (ContinuousLinearMap.apply ℝ F (v (Fin.last n))).iteratedFDeriv_comp_left
    hd (i := n) (by simp)
  exact (congrArg (fun D => D (Fin.init v)) he).symm

/-- Second-order regularity holds on a neighborhood even when smoothness
at the center is given one finite order at a time. -/
theorem along_comm (hf : ContDiffAt ℝ ∞ f x) (u v : E) :
    along u (along v f) =ᶠ[𝓝 x] along v (along u f) := by
  have h₂ : ContDiffAt ℝ 2 f x := hf.of_le (by simp)
  filter_upwards [h₂.eventually (by simp)] with y hy
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun z => fderiv ℝ f z v) y u = fderiv ℝ (fun z => fderiv ℝ f z u) y v
  simp only [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hy.isSymmSndFDerivAt (by simp) u v

end StressTensor.IsingIII.Collision.Symmetry
end
