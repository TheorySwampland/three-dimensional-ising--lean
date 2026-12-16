module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! A moving target is continuous up to zero radius from the right.
Its power substitution continues to work after a small change of
the central parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Track E} {a : E} {d : ℕ}

def unramify (d : ℕ) (z : E × ℝ) := (z.1,z.2^((d:ℝ)⁻¹))

omit [NormedSpace ℝ E] in
theorem unramify_continuous (d : ℕ) : Continuous (unramify (E := E) d) :=
  continuous_fst.prodMk (continuous_snd.rpow_const (fun _ => Or.inr (by positivity)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem unramify_zero (a : E) (hd : 0 < d) : unramify d (a,(0:ℝ)) = (a,0) := by
  simp only [unramify,Real.zero_rpow (show (d:ℝ)⁻¹ ≠ 0 by positivity)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ramify_unramify (hd : 0 < d) (b : Track E) {z : E × ℝ} (hz : 0 ≤ z.2) :
    ramify d b (unramify d z) = b z := by
  simp only [ramify,unramify,Real.rpow_inv_natCast_pow hz hd.ne']

theorem at_zero_near (h : AnalyticAt ℝ b (a,0)) :
    ∀ᶠ y in 𝓝 a, AnalyticAt ℝ b (y,0) := by
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact ht.eventually h.eventually_analyticAt

theorem Branch.near (h : Branch b a) : ∀ᶠ y in 𝓝 a, Branch b y := by
  obtain ⟨d,hd,h⟩ := h
  exact (at_zero_near h).mono fun _ hy => ⟨d,hd,hy⟩

theorem Branch.tendsto (h : Branch b a) :
    Tendsto b (𝓝[{z : E × ℝ | 0 ≤ z.2}] (a,(0:ℝ))) (𝓝 (b (a,0))) := by
  obtain ⟨d,hd,h⟩ := h
  have ht := (unramify_continuous d).tendsto' (a,(0:ℝ)) (a,0) (unramify_zero a hd)
  have hg : AnalyticAt ℝ (ramify d b) (a,0) := h
  have hu : ramify d b (a,(0:ℝ)) = b (a,0) := by simp [ramify,zero_pow hd.ne']
  rw [← hu]
  refine ((hg.continuousAt.tendsto.comp ht).mono_left nhdsWithin_le_nhds).congr' ?_
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ hz => ramify_unramify hd b hz

theorem Branch.continuous_pos (h : Branch b a) :
    ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → ContinuousAt b z := by
  obtain ⟨d,hd,h⟩ := h
  have ht := (unramify_continuous d).tendsto' (a,(0:ℝ)) (a,0) (unramify_zero a hd)
  have hg : AnalyticAt ℝ (ramify d b) (a,0) := h
  filter_upwards [ht.eventually hg.eventually_analyticAt] with z hz hp
  refine (hz.continuousAt.comp (unramify_continuous d).continuousAt).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact ramify_unramify hd b hy.le

end UniqueCFT.Rigidity.Newton
end
