module

public import UniqueCFT.Analysis.SecondDifferenceBasic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The real centered second difference is the second directional derivative
at an intermediate point. The mean-value form controls the evaluation point
in the same segment and works in arbitrary normed spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative in a fixed direction, without a choice of coordinates. -/
def directionalSecond (v : E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y v) x v

variable {f : E → ℝ} {x : E} {h : ℝ}

/-- Two derivatives are spent by taking a second directional derivative. -/
theorem contDiffAt_directionalSecond {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (n + 1 + 1) f x) (v : E) :
    ContDiffAt ℝ n (directionalSecond v f) x :=
  (((hf.fderiv_right (m := n + 1) le_rfl).clm_apply (contDiffAt_const (c := v))).fderiv_right
    (m := n) le_rfl).clm_apply contDiffAt_const

private theorem hasDerivAt_on_direction (x v : E) (s : ℝ)
    (hf : DifferentiableAt ℝ f (x + s • v)) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + s • v) v) s := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt s hd

/-- Apply the real mean value theorem to a first difference on [-h,0],
then to the first derivative on the resulting segment of length h. -/
private theorem central_slope {g g' g'' : ℝ → ℝ} (hh : 0 < h)
    (hg : ∀ t ∈ Icc (-h) h, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (-h) h, HasDerivAt g' (g'' t) t) :
    ∃ t ∈ Icc (-h) h, (g h - 2 * g 0 + g (-h)) / h ^ 2 = g'' t := by
  let F := fun t => g (t + h) - g t
  let D := fun t => g' (t + h) - g' t
  have hd (t : ℝ) (ht : t ∈ Icc (-h) 0) : HasDerivAt F (D t) t := by
    have h₁ : t + h ∈ Icc (-h) h := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₂ : t ∈ Icc (-h) h := ⟨ht.1, ht.2.trans hh.le⟩
    have ht' : HasDerivAt (fun u : ℝ => g (u + h)) (g' (t + h)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hg (t + h) h₁).comp t ((hasDerivAt_id' t).add_const h)
    exact ht'.sub (hg t h₂)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D (neg_lt_zero.mpr hh)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hi : Icc s (s + h) ⊆ Icc (-h) h :=
    Icc_subset_Icc hs.1.le (by linarith [hs.2])
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope g' g'' (show s < s + h by linarith)
    (fun t ht => (hg' t (hi ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg' t (hi (Ioo_subset_Icc_self ht)))
  refine ⟨t, hi (Ioo_subset_Icc_self ht), ?_⟩
  rw [ht', show s + h - s = h by ring]
  change _ = D s / h
  rw [he]
  simp only [F, zero_add, neg_add_cancel, sub_neg_eq_add]
  ring

/-- A central second difference is attained by a directional second derivative
on the segment. Only values of the differentiability germ along that segment
are needed. -/
theorem secondDifference_eq_directionalSecond (x v : E) (hh : 0 < h)
    (hf : ∀ t ∈ Icc (-h) h, ContDiffAt ℝ 2 f (x + t • v)) :
    ∃ t ∈ Icc (-h) h, secondDifference h v f x = directionalSecond v f (x + t • v) := by
  let g := fun s : ℝ => f (x + s • v)
  let g' := fun s : ℝ => fderiv ℝ f (x + s • v) v
  let g'' := fun s : ℝ => directionalSecond v f (x + s • v)
  have hg (s : ℝ) (hs : s ∈ Icc (-h) h) : HasDerivAt g (g' s) s :=
    hasDerivAt_on_direction x v s ((hf s hs).differentiableAt (by norm_num))
  have hg' (s : ℝ) (hs : s ∈ Icc (-h) h) : HasDerivAt g' (g'' s) s :=
    hasDerivAt_on_direction (f := fun y => fderiv ℝ f y v) x v s
      ((((hf s hs).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const).differentiableAt (by norm_num))
  simpa only [g, g'', zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, secondDifference]
    using central_slope hh hg hg'

/-- Convergence of a centered second difference with only local C² regularity. -/
theorem tendsto_secondDifference (hf : ContDiffAt ℝ 2 f x) (v : E) :
    Tendsto (fun h => secondDifference h v f x) (𝓝[>] 0) (𝓝 (directionalSecond v f x)) := by
  have hc : ContinuousAt (directionalSecond v f) x :=
    (contDiffAt_directionalSecond (n := 0) (by convert hf using 1; norm_num) v).continuousAt
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have ht : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using ht.tendsto 0
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.eventually ((hf.eventually (by simp)).and (hc.eventually_mem hU)))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with h hh hs
  have hm {t : ℝ} (ht' : t ∈ Icc (-h) h) : t ∈ Metric.closedBall (0 : ℝ) r := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht').trans hs.le
  obtain ⟨t, hth, he⟩ := secondDifference_eq_directionalSecond (f := f) x v hh
    (fun _ h' => (hsub (hm h')).1)
  change secondDifference h v f x ∈ U
  rw [he]
  exact (hsub (hm hth)).2

end UniqueCFT
end
