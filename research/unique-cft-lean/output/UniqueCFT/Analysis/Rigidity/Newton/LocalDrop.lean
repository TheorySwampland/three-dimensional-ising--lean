module

public import UniqueCFT.Analysis.Rigidity.Newton.Solves
public import UniqueCFT.Analysis.Rigidity.Newton.CoverMono
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! A nonvanishing angular jet rules out an identically zero central
restriction. Two regular endpoints can therefore be chosen around
the given direction, while the same jet stays nonzero throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {a : E} {u L U : ℝ} {k m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem punctured (hf : AnalyticAt ℝ f ((a,0),u)) (hk : jet f k ((a,0),u) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] u, f ((a,0),t) ≠ 0 := by
  have ha : AnalyticAt ℝ (fun t => f ((a,0),t)) u :=
    hf.comp (f := fun t => ((a,0),t)) (x := u) (analyticAt_const.prod analyticAt_id)
  refine ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz => hk ?_
  have ht : Tendsto (fun t : ℝ => ((a,(0:ℝ)),t)) (𝓝 u) (𝓝 ((a,0),u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he (n : ℕ) : ∀ᶠ t in 𝓝 u, jet f n ((a,0),t) = 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      filter_upwards [ht.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr ih]
        with t h₁ h₂
      exact (vertical (analytic_jet h₁ n)).unique
        ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h₂)
  exact (he k).self_of_nhds

theorem local_drop (ih : Solves A m) (_ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hu : u ∈ Ioo L U) (hf : AnalyticAt ℝ f ((a,0),u))
    (hk : ∃ k ≤ m, jet f k ((a,0),u) ≠ 0) : LocalPattern A f a u L U (m+1) := by
  obtain ⟨k,hm,hk⟩ := hk
  have ht : Tendsto (fun x : E × ℝ => ((x.1,(0:ℝ)),x.2)) (𝓝 (a,u)) (𝓝 ((a,0),u)) :=
    ((continuous_fst.tendsto (a,u)).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (continuous_snd.tendsto (a,u))
  have he := ht.eventually (hf.eventually_analyticAt.and
    ((analytic_jet hf k).continuousAt.eventually_ne hk))
  obtain ⟨s,hs,t,ht',hw⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem ht' (Ioo_mem_nhds hu.1 hu.2))
      (eventually_nhdsWithin_iff.mp (punctured hf hk)))
  let l := u-δ/2
  let w := u+δ/2
  have hl : l < u := sub_lt_self _ (half_pos hδ)
  have hr : u < w := lt_add_of_pos_right _ (half_pos hδ)
  have HH (v : ℝ) (hv : v ∈ Icc l w) := hi (show v ∈ ball u δ by
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [l,w] at hv
    constructor <;> linarith only [hv.1,hv.2,hδ])
  have hL := HH l (left_mem_Icc.mpr (hl.trans hr).le)
  have hU := HH w (right_mem_Icc.mpr (hl.trans hr).le)
  have hh (v : ℝ) (hv : v ∈ Icc l w) (y : E) (hy : y ∈ s) :=
    hw (show (y,v) ∈ s ×ˢ t from ⟨hy,(HH v hv).1.1⟩)
  have hr' (v : ℝ) (hv : v ∈ Icc l w) (hne : v ≠ u) :
      ∀ᶠ y in 𝓝 a, f ((y,0),v) ≠ 0 :=
    (show Tendsto (fun y : E => ((y,(0:ℝ)),v)) (𝓝 a) (𝓝 ((a,0),v)) from
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).eventually
        ((hh v hv a (mem_of_mem_nhds hs)).1.continuousAt.eventually_ne ((HH v hv).2 hne))
  refine ⟨l,w,Ioo_subset_Icc_self hL.1.2,Ioo_subset_Icc_self hU.1.2,hl.trans hr,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl hr),?_⟩
  filter_upwards [hs,eventually_eventually_nhds.mpr hd,hr' _ (left_mem_Icc.mpr (hl.trans hr).le)
    hl.ne,hr' _ (right_mem_Icc.mpr (hl.trans hr).le) hr.ne'] with y hy hy' h₁ h₂ hyA
  exact (ih hyA hy' (hl.trans hr) (fun v hv => (hh v hv y hy).1) h₁ h₂
    (fun v hv => ⟨k,hm,(hh v hv y hy).2⟩)).mono fun _ h =>
      ⟨h.1,⟨(Classical.choice h.2).mono (Nat.le_succ _)⟩⟩

end UniqueCFT.Rigidity.Newton
end
