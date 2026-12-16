module

public import UniqueCFT.Analysis.SecondDifferenceLine
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A pair of centered second differences at independently shrinking positive
steps. An exact mean-value formula avoids any comparison of the two rates.
The directions may be equal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {h k : ℝ} {v w : E}

private theorem secondDifference_contDiffAt (h₀ : ContDiffAt ℝ 2 f x)
    (hplus : ContDiffAt ℝ 2 f (x + k • w)) (hminus : ContDiffAt ℝ 2 f (x - k • w)) :
    ContDiffAt ℝ 2 (secondDifference k w f) x := by
  have hl : ContDiffAt ℝ 2 (fun y => f (y + k • w)) x :=
    hplus.comp x (contDiffAt_id.add contDiffAt_const)
  have hr : ContDiffAt ℝ 2 (fun y => f (y - k • w)) x :=
    hminus.comp x (contDiffAt_id.sub contDiffAt_const)
  exact ((hl.sub (contDiffAt_const.mul h₀)).add hr).div_const _

private theorem fderiv_secondDifference (v : E) (h₀ : DifferentiableAt ℝ f x)
    (hplus : DifferentiableAt ℝ f (x + k • w)) (hminus : DifferentiableAt ℝ f (x - k • w)) :
    fderiv ℝ (secondDifference k w f) x v =
      secondDifference k w (fun y => fderiv ℝ f y v) x := by
  have hl : HasFDerivAt (fun y => f (y + k • w)) (fderiv ℝ f (x + k • w)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      hplus.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (k • w))
  have hr : HasFDerivAt (fun y => f (y - k • w)) (fderiv ℝ f (x - k • w)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      hminus.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (k • w))
  have he := (((hl.fun_sub (h₀.hasFDerivAt.const_mul 2)).fun_add hr).mul_const ((k ^ 2)⁻¹)).fderiv
  unfold secondDifference
  simp only [div_eq_mul_inv, he, smul_apply,
    add_apply, sub_apply, smul_eq_mul]
  exact mul_comm _ _

/-- The directional second derivative commutes with any fixed centered
second difference if the three sampled points have C² neighborhoods. -/
theorem directionalSecond_secondDifference (v : E) (h₀ : ContDiffAt ℝ 2 f x)
    (hplus : ContDiffAt ℝ 2 f (x + k • w)) (hminus : ContDiffAt ℝ 2 f (x - k • w)) :
    directionalSecond v (secondDifference k w f) x =
      secondDifference k w (directionalSecond v f) x := by
  have he : (fun y => fderiv ℝ (secondDifference k w f) y v) =ᶠ[𝓝 x]
      secondDifference k w (fun y => fderiv ℝ f y v) := by
    have hl : Continuous (fun y : E => y + k • w) := by fun_prop
    have hr : Continuous (fun y : E => y - k • w) := by fun_prop
    filter_upwards [h₀.eventually (by simp), (hl.tendsto x).eventually (hplus.eventually (by simp)),
      (hr.tendsto x).eventually (hminus.eventually (by simp))] with y hy hl' hr'
    exact fderiv_secondDifference v (hy.differentiableAt (by norm_num))
      (hl'.differentiableAt (by norm_num)) (hr'.differentiableAt (by norm_num))
  have hd {y : E} (hy : ContDiffAt ℝ 2 f y) :
      DifferentiableAt ℝ (fun z => fderiv ℝ f z v) y :=
    ((hy.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  rw [directionalSecond, he.fderiv_eq]
  exact fderiv_secondDifference v (hd h₀) (hd hplus) (hd hminus)

/-- Both differentiation points lie in the sampled parallelogram, even for
coincident directions or very different positive steps. -/
theorem mixed_secondDifference_eq (x v w : E) (hh : 0 < h) (hk : 0 < k)
    (hf : ∀ a ∈ Icc (-h) h, ∀ b ∈ Icc (-k) k,
      ContDiffAt ℝ 4 f (x + a • v + b • w)) :
    ∃ a ∈ Icc (-h) h, ∃ b ∈ Icc (-k) k,
      secondDifference h v (secondDifference k w f) x =
        directionalSecond w (directionalSecond v f) (x + a • v + b • w) := by
  have h₀ (a) (ha : a ∈ Icc (-h) h) : ContDiffAt ℝ 2 f (x + a • v) := by
    simpa only [zero_smul, add_zero] using
      (hf a ha 0 ⟨neg_nonpos.mpr hk.le, hk.le⟩).of_le (show (2 : ℕ∞ω) ≤ 4 by norm_num)
  have hplus (a) (ha : a ∈ Icc (-h) h) : ContDiffAt ℝ 2 f (x + a • v + k • w) :=
    (hf a ha k ⟨by linarith, le_rfl⟩).of_le (by norm_num)
  have hminus (a) (ha : a ∈ Icc (-h) h) : ContDiffAt ℝ 2 f (x + a • v - k • w) := by
    simpa only [neg_smul, sub_eq_add_neg] using
      (hf a ha (-k) ⟨le_rfl, by linarith⟩).of_le (show (2 : ℕ∞ω) ≤ 4 by norm_num)
  obtain ⟨a, ha, he⟩ := secondDifference_eq_directionalSecond (f := secondDifference k w f) x v hh
    (fun a ha => secondDifference_contDiffAt (h₀ a ha) (hplus a ha) (hminus a ha))
  rw [directionalSecond_secondDifference v (h₀ a ha) (hplus a ha) (hminus a ha)] at he
  refine ⟨a, ha, ?_⟩
  rw [he]
  exact secondDifference_eq_directionalSecond _ w hk fun b hb =>
    contDiffAt_directionalSecond (n := 2) (by convert hf a ha b hb using 1; norm_num) v

/-- Joint positive-step limit of two second differences for a C⁴ germ. -/
theorem tendsto_mixed_secondDifference (hf : ContDiffAt ℝ 4 f x) (v w : E) :
    Tendsto (fun p : ℝ × ℝ => secondDifference p.1 v (secondDifference p.2 w f) x)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (directionalSecond w (directionalSecond v f) x)) := by
  have hd : ContDiffAt ℝ 2 (directionalSecond v f) x :=
    contDiffAt_directionalSecond (n := 2) (by convert hf using 1; norm_num) v
  have hc : ContinuousAt (directionalSecond w (directionalSecond v f)) x :=
    (contDiffAt_directionalSecond (n := 0) (by convert hd using 1; norm_num) w).continuousAt
  have ht : Tendsto (fun p : ℝ × ℝ => x + p.1 • v + p.2 • w) (𝓝 (0, 0)) (𝓝 x) := by
    have h : Continuous (fun p : ℝ × ℝ => x + p.1 • v + p.2 • w) := by fun_prop
    simpa only [zero_smul, add_zero] using h.tendsto (0, 0)
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.eventually ((hf.eventually (by simp)).and (hc.eventually_mem hU)))
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < r :=
    (show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))
  refine (hsmall.prod_mk hsmall).mono ?_
  rintro ⟨h, k⟩ ⟨⟨hh, hh'⟩, hk, hk'⟩
  have hm {a b : ℝ} (ha : a ∈ Icc (-h) h) (hb : b ∈ Icc (-k) k) :
      (a, b) ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) r := by
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le ((abs_le.mpr ha).trans hh'.le) ((abs_le.mpr hb).trans hk'.le)
  obtain ⟨a, ha, b, hb, he⟩ := mixed_secondDifference_eq (f := f) x v w hh hk
    (fun _ ha _ hb => (hsub (hm ha hb)).1)
  change secondDifference h v (secondDifference k w f) x ∈ U
  rw [he]
  exact (hsub (hm ha hb)).2

end UniqueCFT
end
