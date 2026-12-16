module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Commutation of the parameter derivative with the Schwartz spatial
differential. This keeps all estimates at derivative order zero after
iterating the construction in a linear-map-valued target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open scoped ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derivative_slice {F : ℝ × V → E} (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : V) :
    fderiv ℝ (fun y => F (t,y)) x =
      (fderiv ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
  have hx : HasFDerivAt (fun y : V => (t,y)) (ContinuousLinearMap.inr ℝ ℝ V) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp x hx).fderiv

private theorem derivative_time {F : ℝ × V → E} (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : V) :
    HasDerivAt (fun s => F (s,x)) (fderiv ℝ F (t,x) (1,0)) t :=
  (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem mixed_derivative {F : ℝ × V → E} (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : V) :
    HasDerivAt (fun s => fderiv ℝ (fun y => F (s,y)) x)
      (fderiv ℝ (fun y => fderiv ℝ F (t,y) (1,0)) x) t := by
  let I := ContinuousLinearMap.inr ℝ ℝ V
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  have he := (derivative_time hd t x).clm_comp (hasDerivAt_const t I)
  simp only [ContinuousLinearMap.comp_zero, add_zero] at he
  simp_rw [derivative_slice hf]
  apply he.congr_deriv
  have hh := (hd.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    (show HasFDerivAt (fun y : V => (t,y)) I x from
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have h := (hh.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : V)) x)).fderiv
  exact ContinuousLinearMap.ext fun v => by
    erw [h]
    simp only [ContinuousLinearMap.comp_apply, add_apply, zero_apply,
      map_zero, zero_add]
    exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable {u v : ℝ → SchwartzMap V E}

/-- Spatially differentiating a joint smooth curve of tests preserves
joint smoothness. -/
theorem smooth_slice_fderiv (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × V => SchwartzMap.fderivCLM ℝ V E (u p.1) p.2) := by
  have he (t : ℝ) (x : V) := derivative_slice hu t x
  simp only at he
  simp_rw [SchwartzMap.fderivCLM_apply, he]
  exact (hu.fderiv_right (by simp)).clm_comp contDiff_const

theorem hasDerivAt_slice_fderiv (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hv : ∀ t x, HasDerivAt (fun s => u s x) (v t x) t) (t : ℝ) (x : V) :
    HasDerivAt (fun s => SchwartzMap.fderivCLM ℝ V E (u s) x)
      (SchwartzMap.fderivCLM ℝ V E (v t) x) t := by
  have he : (v t : V → E) = fun y =>
      fderiv ℝ (fun p : ℝ × V => u p.1 p.2) (t,y) (1,0) :=
    funext fun y => (hv t y).unique (derivative_time hu t y)
  simp only [SchwartzMap.fderivCLM_apply, he]
  exact mixed_derivative hu t x

end UniqueCFT.GNS
end
