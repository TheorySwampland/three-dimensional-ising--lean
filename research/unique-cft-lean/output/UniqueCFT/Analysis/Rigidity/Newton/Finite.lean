module

public import UniqueCFT.Analysis.Rigidity.CenterParameter
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity

/-! Uniform finite angular order on a compact interval. A flat jet at
one angular value forces the analytic restriction to vanish throughout
the interval, contradicting the value at its left endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U : ℝ} {f : (E × ℝ) × ℝ → ℝ}

private theorem angular_order (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u))
    (hl : f ((a,0),L) ≠ 0) (u : ℝ) (hu : u ∈ Icc L U) :
    ∃ k : ℕ, jet f k ((a,0),u) ≠ 0 := by
  by_contra! hz
  let b := fun _ : E × ℝ => u
  let x := (a,(0:ℝ))
  have hg : AnalyticAt ℝ f (x,b x+0) := by
    rw [add_zero]
    exact hf u hu
  have he : ∀ j, coeff (shifted b f) j x = 0 := by
    intro j
    have hj := jet_shifted (z := (x,0)) hg (show AnalyticAt ℝ b x from analyticAt_const) j
    rw [jet_eq_factorial (analytic_shifted hg analyticAt_const),add_zero,hz] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by positivity)
  have hc := zero_line (analytic_shifted hg analyticAt_const) he
  have ht : Tendsto (fun v => v-u) (𝓝 u) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ => v-u) := continuous_id'.sub continuous_const
    exact hc.tendsto' u _ (sub_self u)
  have hm : (fun v => f (x,v)) =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [ht.eventually hc] with v hv
    simpa only [shifted,b,add_sub_cancel] using hv
  have ha : AnalyticOnNhd ℝ (fun v => f (x,v)) (Icc L U) :=
    fun v hv => (hf v hv).comp (f := fun w => (x,w)) (x := v)
      (analyticAt_const.prod analyticAt_id)
  exact hl (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    hu hm (left_mem_Icc.mpr hLU.le))

theorem finite_order (hLU : L < U)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u)) (hl : f ((a,0),L) ≠ 0) :
    ∃ m : ℕ, ∀ u ∈ Icc L U, ∃ k ≤ m, jet f k ((a,0),u) ≠ 0 := by
  apply (isCompact_Icc (a := L) (b := U)).induction_on
    (p := fun s => ∃ m : ℕ, ∀ u ∈ s, ∃ k ≤ m, jet f k ((a,0),u) ≠ 0)
  · exact ⟨0,by simp⟩
  · rintro s t h ⟨m,hm⟩
    exact ⟨m,fun u hu => hm u (h hu)⟩
  · rintro s t ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m,?_⟩
    rintro u (hu | hu)
    · obtain ⟨k,hk,h⟩ := hn u hu
      exact ⟨k,hk.trans (le_max_left _ _),h⟩
    obtain ⟨k,hk,h⟩ := hm u hu
    exact ⟨k,hk.trans (le_max_right _ _),h⟩
  intro u hu
  obtain ⟨k,hk⟩ := angular_order hLU hf hl u hu
  have ht : Tendsto (fun v : ℝ => ((a,(0:ℝ)),v)) (𝓝 u) (𝓝 ((a,0),u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hr := ht.eventually ((analytic_jet (hf u hu) k).continuousAt.eventually_ne hk)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds hr,k,fun v hv => ⟨k,le_rfl,hv⟩⟩

end UniqueCFT.Rigidity.Newton
end
