module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakTransform
public import UniqueCFT.Analysis.Rigidity.Chain.WeakLocal
public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of coordinates acts on both arguments of the pairing.
The first argument absorbs the inverse map of the transformed residual.
An arbitrarily small primitive constant stays arbitrarily small. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {ω : Form E}
    (e : F ≃L[ℝ] E)

def pullResidual (f : E → E) (x : F) : F := e.symm (f (e x))

def pullField (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ F E ℝ).flip (e : F →L[ℝ] E)).comp
    (G (e x))).comp (e : F →L[ℝ] E)

theorem pullField_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x a b : F) :
    pullField e G x a b = G (e x) (e a) (e b) := rfl

theorem pull_paired (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E) :
    paired (pullField e G) (pullResidual e f) = pull e (paired G f) := by
  ext x b
  rw [paired,pullField_apply,pullResidual,e.apply_symm_apply]
  rfl

theorem pullField_contDiff (hg : ContDiffAt ℝ 1 G 0) : ContDiffAt ℝ 1 (pullField e G) 0 := by
  have h : ContDiffAt ℝ 1 (fun x => G (e x)) 0 :=
    (show ContDiffAt ℝ 1 G (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  exact (contDiffAt_const.clm_comp h).clm_comp contDiffAt_const

theorem pullResidual_analytic (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (pullResidual e f) 0 :=
  (e.symm.toContinuousLinearMap.analyticAt _).comp
    ((show AnalyticAt ℝ f (e 0) by rwa [map_zero]).comp (e.toContinuousLinearMap.analyticAt _))

theorem pullResidual_zero (hz : f 0 = 0) : pullResidual e f 0 = 0 := by
  rw [pullResidual,map_zero,hz,map_zero]

theorem pullResidual_deriv [CompleteSpace E] (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0:F), ∀ a, e (fderiv ℝ (pullResidual e f) x a) = fderiv ℝ f (e x) (e a) := by
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  filter_upwards [ht.eventually hf.eventually_analyticAt] with x hx
  have hd : HasFDerivAt (pullResidual e f)
      (e.symm.toContinuousLinearMap.comp ((fderiv ℝ f (e x)).comp e.toContinuousLinearMap)) x :=
    e.symm.hasFDerivAt.comp x (hx.differentiableAt.hasFDerivAt.comp x e.hasFDerivAt)
  intro a
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,e.apply_symm_apply]
  rfl

theorem pull_skew [CompleteSpace E] (hf : AnalyticAt ℝ f 0)
    (hs : ∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a b,
      |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 (0:F), ∀ a b,
      |pullField e G x (fderiv ℝ (pullResidual e f) x a) b-
        pullField e G x (fderiv ℝ (pullResidual e f) x b) a| ≤
          B*‖pullResidual e f x‖*‖a‖*‖b‖ := by
  obtain ⟨A,hA⟩ := hs
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  refine ⟨|A| *(scale e)^3,?_⟩
  filter_upwards [pullResidual_deriv e hf,ht.eventually hA] with x hd hx
  intro a b
  rw [pullField_apply,pullField_apply,hd,hd,pullResidual]
  have ha := scale_pos e
  have h₁ := mul_le_mul (le_abs_self A) (scale_inverse e (f (e x)))
    (norm_nonneg _) (abs_nonneg _)
  have h₂ := mul_le_mul h₁ (scale_bound e a) (norm_nonneg _) (by positivity)
  exact (hx (e a) (e b)).trans ((mul_le_mul h₂ (scale_bound e b)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem WeakLocal.push (h : WeakLocal (pullResidual e f) (pull e ω)) : WeakLocal f ω := by
  intro ε hε
  have ha := scale_pos e.symm
  obtain ⟨S,hs,H,C,hC,hp⟩ := h (ε/(scale e.symm)^2) (by positivity)
  let U := e.symm ⁻¹' S
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.symm.continuous.tendsto 0
  have he : e ⁻¹' U = S := by
    ext x
    simp only [U,mem_preimage,e.symm_apply_apply]
  refine ⟨U,ht hs,_,_,(le_div_iff₀ (by positivity)).mp hC,push_weak_primitive e (H := H) ?_⟩
  rwa [he]

theorem WeakLocal.of_pull (h : WeakLocal (pullResidual e f)
    (paired (pullField e G) (pullResidual e f))) : WeakLocal f (paired G f) := by
  rw [pull_paired] at h
  exact WeakLocal.push e h

end UniqueCFT.Rigidity.Chain
end
