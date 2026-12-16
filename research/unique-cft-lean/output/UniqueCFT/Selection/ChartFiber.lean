module

public import UniqueCFT.Selection.ChartGrid
import Mathlib.Tactic.Linarith

/-! Cluster values of a second sequence observed on a regular grid
over a stable limit of the first trajectory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {Y : ℝ → X}
    {G V : Set X} {x : X} {g : ChartGrid ℕ} {z : ℕ → Z} {K : Set Z}

namespace ChartGrid

variable (g)

/-- Cluster values of grid data over one specified observation. -/
def fiber (Y : ℝ → X) (z : ℕ → Z) (x : X) : Set Z :=
  {p | ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
    Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x) ∧ Tendsto (z ∘ j) atTop (𝓝 p)}

theorem additive_time (h : ∀ j k, g.shift j k = j+k) (j k : ℕ) :
    g.time (j+k) = g.time j + k * g.step := by
  rw [← h, g.shift_time]

theorem time_strict (h : ∀ j k, g.shift j k = j+k) : StrictMono g.time := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [g.additive_time h, Nat.cast_one, one_mul]
  exact lt_add_of_pos_right _ g.step_pos

theorem time_atTop (h : ∀ j k, g.shift j k = j+k) : Tendsto g.time atTop atTop := by
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const g.step_pos
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_left atTop (g.time 0) ht)
  intro j
  simpa only [zero_add] using (g.additive_time h 0 j).symm.le

theorem index_atTop (h : ∀ j k, g.shift j k = j+k)
    {j : ℕ → ℕ} (ht : Tendsto (g.time ∘ j) atTop atTop) : Tendsto j atTop atTop := by
  exact tendsto_atTop.mpr fun k =>
    (ht.eventually_ge_atTop (g.time k)).mono fun _ hn => (g.time_strict h).le_iff_le.mp hn

variable {g}

theorem fiber_nonempty (h : ∀ j k, g.shift j k = j+k)
    (hK : IsCompact K) (hz : ∀ j, z j ∈ K) (hs : StableOn Y G)
    (hx : x ∈ G) (hc : x ∈ clusterSet Y) : (g.fiber Y z x).Nonempty := by
  obtain ⟨t,ht,hx'⟩ := hc
  obtain ⟨p,_,k,hk,hp⟩ := hK.tendsto_subseq (fun j => hz (g.start (t j)))
  exact ⟨p, g.start ∘ t ∘ k, g.index_atTop h ((g.start_late ht).comp hk.tendsto_atTop),
    (g.start_limit hs ht hx hx').comp hk.tendsto_atTop,hp⟩

theorem fiber_subset (hK : IsCompact K) (hz : ∀ j, z j ∈ K) : g.fiber Y z x ⊆ K := by
  rintro _ ⟨j,_,_,hp⟩
  exact hK.isClosed.mem_of_tendsto hp (.of_forall fun _ => hz _)

theorem fiber_closed : IsClosed (g.fiber Y z x) := by
  apply IsSeqClosed.isClosed
  intro p q hp hq
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hm (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ dist (Y (g.time j)) x < ε k ∧
      dist (z j) (p k) < ε k := by
    obtain ⟨j,hj,hY,hz⟩ := hp k
    obtain ⟨l,h₁,h₂,h₃⟩ := ((hj.eventually_ge_atTop k).and
      ((Metric.tendsto_nhds.mp hY _ (he k)).and (Metric.tendsto_nhds.mp hz _ (he k)))).exists
    exact ⟨j l,h₁,h₂,h₃⟩
  choose j hj hu hv using hm
  refine ⟨j,tendsto_atTop_mono hj tendsto_id,tendsto_iff_dist_tendsto_zero.mpr ?_,
    hq.congr_dist ?_⟩
  · exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hu k).le) ht
  · exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => (dist_comm _ _).trans_le (hv k).le) ht

theorem fiber_compact (hK : IsCompact K) (hz : ∀ j, z j ∈ K) :
    IsCompact (g.fiber Y z x) :=
  hK.of_isClosed_subset fiber_closed (fiber_subset hK hz)

/-- A neighborhood of the entire fiber already controls all late
points over a sufficiently small neighborhood in the base. -/
theorem fiber_late (hK : IsCompact K) (hz : ∀ j, z j ∈ K)
    {U : Set Z} (ho : IsOpen U) (hu : g.fiber Y z x ⊆ U) :
    ∃ W ∈ 𝓝 x, ∀ᶠ j in atTop, Y (g.time j) ∈ W → z j ∈ U := by
  by_contra! hn
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hb (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ Y (g.time j) ∈ Metric.ball x (ε k) ∧ z j ∉ U :=
    frequently_atTop.mp (hn _ (Metric.ball_mem_nhds x (he k))) k
  choose j hj hy hv using hb
  obtain ⟨p,_,l,hl,hp⟩ := hK.tendsto_subseq (fun k => hz (j k))
  have hx : Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (Metric.mem_ball.mp (hy k)).le) ht)
  have hm : p ∈ g.fiber Y z x := ⟨j ∘ l,(tendsto_atTop_mono hj tendsto_id).comp hl.tendsto_atTop,
    hx.comp hl.tendsto_atTop,hp⟩
  obtain ⟨k,hk⟩ := (hp.eventually (ho.mem_nhds (hu hm))).exists
  exact hv (l k) hk

end ChartGrid
end UniqueCFT.Selection
end
