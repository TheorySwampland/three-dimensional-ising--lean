module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Smooth superposition on a compact path space. The derivative acts
pointwise, with one remainder bound for the entire path. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation.Variation.Path

open Filter Asymptotics
open scoped Topology ContDiff

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def applyPath : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ (fun A h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun A g h => ContinuousMap.ext fun t => (A t).map_add (g t) (h t))
      (fun c A h => ContinuousMap.ext fun t => (A t).map_smul c (h t))
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) B 1 ?_
  intro A h
  rw [one_mul]
  refine (ContinuousMap.norm_le (B A h) (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
    fun t => ?_
  exact ((A t).le_opNorm (h t)).trans (mul_le_mul (A.norm_coe_le_norm t)
    (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

private theorem comp_derivative {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (γ : C(K,E)) :
    HasFDerivAt (fun η : C(K,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp η)
      (applyPath ((⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩ : C(E, E →L[ℝ] F)).comp γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hu := (hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [Metric.ball_mem_nhds γ hδ] with η hη
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  have ht : η t ∈ Metric.ball (γ t) δ :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hη)
  have hb (x : E) (hx : x ∈ Metric.ball (γ t) δ) :
      ‖fderiv ℝ f x - fderiv ℝ f (γ t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hclose hx).le
  have hr := (convex_ball (γ t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf.differentiable (by simp) x) hb (Metric.mem_ball_self hδ) ht
  exact hr.trans (mul_le_mul_of_nonneg_left ((η - γ).norm_coe_le_norm t) hε.le)

/-- A compactly supported smooth vector field induces a smooth map on
continuous paths with the sup norm. -/
theorem smooth_comp {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun γ : C(K,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp γ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_postcomp _
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    have hd := (contDiff_infty_iff_fderiv.mp hf).2
    exact ⟨_, applyPath.contDiff.comp (ih hd (hc.fderiv ℝ)), comp_derivative hf hc⟩

end StressTensor.IsingIII.Deformation.Variation.Path
end
