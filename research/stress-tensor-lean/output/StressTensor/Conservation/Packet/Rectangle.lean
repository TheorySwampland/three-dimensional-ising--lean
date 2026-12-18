module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Mixed first differences of a C² germ. We take each mean value on
the physical square, so the two steps can shrink simultaneously. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Packet

open Filter Set
open scoped Topology

private def first (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ F p (1, 0)
private def mixed (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ (first F) p (0, 1)

variable {F : ℝ × ℝ → ℝ} {s t h : ℝ}

private theorem first_smooth {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 1 (first F) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem first_deriv (hf : ContDiffAt ℝ 2 F (s, t)) :
    HasDerivAt (fun u => F (u, t)) (first F (s, t)) s :=
  (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

private theorem mixed_deriv (hf : ContDiffAt ℝ 2 F (s, t)) :
    HasDerivAt (fun u => first F (s, u)) (mixed F (s, t)) t :=
  ((first_smooth hf).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

private theorem rectangle_mvt (hh : 0 < h)
    (hf : ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h, ContDiffAt ℝ 2 F (a, b)) :
    ∃ a ∈ Icc 0 h, ∃ b ∈ Icc 0 h,
      (F (h, h) - F (0, h) - (F (h, 0) - F (0, 0))) / h ^ 2 = mixed F (a, b) := by
  let G (a : ℝ) := F (a, h) - F (a, 0)
  let D (a : ℝ) := first F (a, h) - first F (a, 0)
  have hd (a : ℝ) (ha : a ∈ Icc 0 h) : HasDerivAt G (D a) a :=
    (first_deriv (hf a ha h (right_mem_Icc.mpr hh.le))).sub
      (first_deriv (hf a ha 0 (left_mem_Icc.mpr hh.le)))
  obtain ⟨a, ha, hea⟩ := exists_hasDerivAt_eq_slope G D hh
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => hd a (Ioo_subset_Icc_self ha))
  have hda (b : ℝ) (hb : b ∈ Icc 0 h) := mixed_deriv (hf a (Ioo_subset_Icc_self ha) b hb)
  obtain ⟨b, hb, heb⟩ := exists_hasDerivAt_eq_slope (fun b => first F (a, b))
    (fun b => mixed F (a, b)) hh
    (fun b hb => (hda b hb).continuousAt.continuousWithinAt)
    (fun b hb => hda b (Ioo_subset_Icc_self hb))
  refine ⟨a, Ioo_subset_Icc_self ha, b, Ioo_subset_Icc_self hb, ?_⟩
  rw [heb]
  change _ = D a / (h - 0)
  rw [hea, sub_zero]
  unfold G
  ring

/-- If the first partial vanishes on the second coordinate axis, the
mixed rectangle quotient converges to zero. The value of the germ on
the rest of either coordinate axis is unrestricted. -/
theorem rectangle_limit (hf : ContDiffAt ℝ 2 F (0, 0))
    (hz : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun u => F (u, t)) 0 0) :
    Tendsto (fun h : ℝ => (F (h, h) - F (0, h) - (F (h, 0) - F (0, 0))) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hol : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hzero : (fun t => first F (0, t)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hol.eventually (hf.eventually (by simp)), hz] with t ht ht'
    exact (first_deriv ht).unique ht'
  have hm : mixed F (0, 0) = 0 :=
    (mixed_deriv hf).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hc : ContinuousAt (mixed F) (0, 0) :=
    (((first_smooth hf).fderiv_right (m := 0) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).continuousAt
  refine tendsto_def.mpr fun U hU => ?_
  have hU' : U ∈ 𝓝 (mixed F (0, 0)) := by rwa [hm]
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hf.eventually (by simp)).and (hc.eventually_mem hU'))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with h hh hh'
  have small {a b : ℝ} (ha : a ∈ Icc 0 h) (hb : b ∈ Icc 0 h) :
      (a, b) ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) r := by
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    exact max_le (ha.2.trans (le_of_lt hh')) (hb.2.trans (le_of_lt hh'))
  obtain ⟨a, ha, b, hb, he⟩ := rectangle_mvt (F := F) hh fun _ ha _ hb =>
    (hsub (small ha hb)).1
  change (F (h, h) - F (0, h) - (F (h, 0) - F (0, 0))) / h ^ 2 ∈ U
  rw [he]
  exact (hsub (small ha hb)).2

end StressTensor.Conservation.Packet
end
