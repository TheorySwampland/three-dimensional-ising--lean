module

public import UniqueCFT.Analysis.Rigidity.Chain.WeakCenter
import Mathlib.Tactic.Positivity

/-! The gain and loss constants for local centers can be chosen
before selecting the zero. The radius and the exponent may depend
on that zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem Relative.near_weak_centers (h : Relative G f) (hf : AnalyticAt ℝ f 0) :
    ∃ a > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ y in 𝓝 (0:E), f y = 0 →
      Chain.WeakLocal (fun x => f (y+x)) (fun x => paired G f (y+x)) →
      ∃ H : Center (fun x => f (y+x)), H.a = a ∧ H.b = 1 ∧ H.L = L := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨k,hk,hpos⟩ := h.positive
  let κ := k/2
  have hκ : 0 < κ := half_pos hk
  have hd := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hm := smallPair_of_flat hd (paired_flat h.field hd h.vanishes)
    (show 0 < κ/24 by positivity)
  have hp := paired_pos h.field.continuousAt hk hpos
  have hb : ∀ᶠ x in 𝓝 (0:E), ‖paired G f x‖ ≤ K * ‖f x‖ :=
    Eventually.mono (closedBall_mem_nhds _ hr) (hs r le_rfl).1
  refine ⟨κ/2,by positivity,κ/4+K^2/κ,by positivity,?_⟩
  filter_upwards [hm.translate,hf.eventually_analyticAt,
    eventually_eventually_nhds.mpr hp,eventually_eventually_nhds.mpr hb]
    with y hy hf' hp' hb'
  intro hz hgeom
  have hl : Tendsto (fun x : E => y+x) (𝓝 0) (𝓝 y) :=
    (continuous_const.add continuous_id').tendsto' 0 y (add_zero y)
  have ha : AnalyticAt ℝ (fun x => f (y+x)) 0 :=
    hf'.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero y)
  exact hgeom.center_one ha (by rw [add_zero,hz]) hy hκ hK (hl.eventually hb')
    ((hl.eventually hp').mono fun x hx => hx (f (y+x)))

theorem Relative.hasCenter_of_weak (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hw : Chain.WeakLocal f (paired G f)) : Nonempty (Center f) := by
  obtain ⟨a,_,L,_,hs⟩ := h.near_weak_centers hf
  have ht := hs.self_of_nhds h.vanishes
  simp only [zero_add] at ht
  have hu : Nonempty (Center (fun x => f (0+x))) := ⟨(ht hw).choose⟩
  simpa only [zero_add] using hu

end UniqueCFT.Rigidity
end
