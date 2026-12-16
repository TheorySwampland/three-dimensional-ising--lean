module

public import UniqueCFT.Analysis.Rigidity.Curl
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The term G Df has a local Lipschitz bound. The remaining term
in the derivative of the pairing is bounded by the residual itself.
This requires only one continuous derivative of the pairing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {A K : ℝ}

private theorem size {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (h : ContDiffAt ℝ 1 g 0) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ‖g x‖ ≤ B ∧ ∀ u, ‖fderiv ℝ g x u‖ ≤ B*‖u‖ := by
  let B := ‖g 0‖ + ‖fderiv ℝ g 0‖ + 1
  have h₁ : ‖g 0‖ < B := by unfold B; linarith only [norm_nonneg (fderiv ℝ g 0)]
  have h₂ : ‖fderiv ℝ g 0‖ < B := by unfold B; linarith only [norm_nonneg (g 0)]
  refine ⟨B,(norm_nonneg _).trans_lt h₁,?_⟩
  filter_upwards [h.continuousAt.norm.eventually (eventually_lt_nhds h₁),
    (h.continuousAt_fderiv one_ne_zero).norm.eventually (eventually_lt_nhds h₂)] with x hx hy
  exact ⟨hx.le,(fderiv ℝ g x).le_of_opNorm_le hy.le⟩

private theorem error (x : E) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ G x) (hK : ∀ u, ‖fderiv ℝ G x u‖ ≤ K*‖u‖)
    (hk : 0 ≤ K) :
    ‖fderiv ℝ (paired G f) x - (G x).comp (fderiv ℝ f x)‖ ≤ K*‖f x‖ := by
  unfold paired
  rw [fderiv_clm_apply hg hf]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    add_sub_cancel_left]
  exact ((fderiv ℝ G x u).le_of_opNorm_le (hK u) (f x)).trans_eq (mul_right_comm _ _ _)

variable [CompleteSpace E]

private theorem bounds (hf : AnalyticAt ℝ f 0) (hg : ContDiffAt ℝ 1 G 0) (A : ℝ) :
    ∃ K ≥ (1:ℝ), A ≤ K ∧ ∃ R > (0:ℝ), ∀ x ∈ closedBall 0 R,
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ G x ∧ (∀ u, ‖fderiv ℝ G x u‖ ≤ K*‖u‖) ∧
      ‖paired G f x‖ ≤ K*‖f x‖ ∧ ∀ y ∈ closedBall 0 R, ‖f x-f y‖ ≤ K*‖y-x‖ ∧
        ‖fderiv ℝ (paired G f) x-fderiv ℝ (paired G f) y‖ ≤ K*(‖f x‖+‖f y‖+‖y-x‖) := by
  obtain ⟨L,T,hT,hL⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨M,U,hU,hM⟩ := (hg.clm_comp (hf.fderiv.contDiffAt (n := 1))).exists_lipschitzOnWith
  obtain ⟨B,hB,hb⟩ := size hg
  let K := (L:ℝ)+M+B+|A|+1
  have hk : 1 ≤ K := by unfold K; linarith only [M.coe_nonneg,L.coe_nonneg,hB,abs_nonneg A]
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hL' : (L:ℝ) ≤ K := by unfold K; linarith only [M.coe_nonneg,hB,abs_nonneg A]
  have hM' : (M:ℝ) ≤ K := by unfold K; linarith only [L.coe_nonneg,hB,abs_nonneg A]
  have hB' : B ≤ K := by unfold K; linarith only [M.coe_nonneg,L.coe_nonneg,abs_nonneg A]
  have ha : A ≤ K := by unfold K; linarith only [M.coe_nonneg,L.coe_nonneg,hB,le_abs_self A]
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:E), x ∈ T from hT).and
      ((show ∀ᶠ x in 𝓝 (0:E), x ∈ U from hU).and
      (hf.eventually_analyticAt.and ((hg.eventually (by simp)).and hb))))
  refine ⟨K,hk,ha,R,hR,?_⟩
  intro x hx
  obtain ⟨hxT,hxU,hfx,hgx,h₀,h₁⟩ := h hx
  have hx' := hfx.differentiableAt
  have hg' := hgx.differentiableAt one_ne_zero
  have hg₁ (u) := (h₁ u).trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg u))
  refine ⟨hx',hg',hg₁,(G x).le_of_opNorm_le (h₀.trans hB') _,fun y hy => ?_⟩
  obtain ⟨hyT,hyU,hfy,hgy,_,h₂⟩ := h hy
  refine ⟨(lipschitzOnWith_iff_norm_sub_le.mp hL hxT hyT).trans ?_,?_⟩
  · rw [norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
  let P := fun z => (G z).comp (fderiv ℝ f z)
  have hu : ‖P x-P y‖ ≤ K*‖y-x‖ := by
    rw [norm_sub_rev y x]
    exact (lipschitzOnWith_iff_norm_sub_le.mp hM hxU hyU).trans
      (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P x) _).trans ?_
  have hy' : ‖P y-fderiv ℝ (paired G f) y‖ ≤ K*‖f y‖ := by
    refine (norm_sub_rev (P y) (fderiv ℝ (paired G f) y)).le.trans ?_
    exact error y hfy.differentiableAt (hgy.differentiableAt one_ne_zero)
      (fun u => (h₂ u).trans (mul_le_mul_of_nonneg_right hB' (norm_nonneg u))) hk'
  refine (add_le_add (error x hx' hg' hg₁ hk')
    ((norm_sub_le_norm_sub_add_norm_sub _ (P y) _).trans (add_le_add hu hy'))).trans_eq ?_
  ring

theorem oscillation (hf : AnalyticAt ℝ f 0) (hg : ContDiffAt ℝ 1 G 0) :
    ∃ K > (0:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall 0 R,
      DifferentiableAt ℝ (paired G f) x ∧ ‖paired G f x‖ ≤ K*‖f x‖ ∧
      ∀ y ∈ closedBall 0 R, ‖f x-f y‖ ≤ K*‖y-x‖ ∧
        ‖fderiv ℝ (paired G f) x-fderiv ℝ (paired G f) y‖ ≤ K*(‖f x‖+‖f y‖+‖y-x‖) := by
  obtain ⟨K,hK,_,R,hR,h⟩ := bounds hf hg 0
  refine ⟨K,zero_lt_one.trans_le hK,R,hR,fun x hx => ?_⟩
  obtain ⟨hx',hg',_,hb,hh⟩ := h x hx
  exact ⟨hg'.clm_apply hx',hb,hh⟩

theorem relative (hf : AnalyticAt ℝ f 0) (hg : ContDiffAt ℝ 1 G 0)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ u v,
      |G x (fderiv ℝ f x u) v-G x (fderiv ℝ f x v) u| ≤ A*‖f x‖*‖u‖*‖v‖) :
    ∃ K ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall 0 R,
      DifferentiableAt ℝ (paired G f) x ∧ ‖paired G f x‖ ≤ K*‖f x‖ ∧
      (∀ u v, |fderiv ℝ (paired G f) x u v - fderiv ℝ (paired G f) x v u| ≤
        2*(K*‖f x‖)*‖u‖*‖v‖) ∧
      ∀ y ∈ closedBall 0 R, ‖f x-f y‖ ≤ K*‖y-x‖ ∧
        ‖fderiv ℝ (paired G f) x-fderiv ℝ (paired G f) y‖ ≤ K*(‖f x‖+‖f y‖+‖y-x‖) := by
  obtain ⟨K,hK,hA,R,hR,h⟩ := bounds hf hg A
  obtain ⟨r,hr,hs'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hs
  have hd : K ≤ 2*K := by linarith only [hK]
  have hm := closedBall_subset_closedBall (x := (0:E)) (min_le_left R r)
  refine ⟨2*K,hK.trans hd,min R r,lt_min hR hr,fun x hx => ?_⟩
  obtain ⟨hx',hg',hG,hb,hh⟩ := h x (hm hx)
  refine ⟨hg'.clm_apply hx',hb.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),
    paired_skew hg' hx' hG (by linarith only [hA,hK])
      (hs' (closedBall_subset_closedBall (min_le_right _ _) hx)),fun y hy => ?_⟩
  obtain ⟨hy',hy''⟩ := hh y (hm hy)
  exact ⟨hy'.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),
    hy''.trans (mul_le_mul_of_nonneg_right hd (by positivity))⟩

end UniqueCFT.Rigidity.Chain.Tariff
end
