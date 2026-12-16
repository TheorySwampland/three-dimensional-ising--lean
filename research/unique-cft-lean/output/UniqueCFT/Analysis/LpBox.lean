module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Uniform compactness of tables on successive finite windows.
The coordinate spaces may grow with the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.LpBox

open Filter Set Metric
open scoped Topology ENNReal

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    {b : ℕ → ℝ} {f : ∀ n, E n}

def bounded (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, ‖f n‖ ≤ b n) : lp E ∞ :=
  ⟨f, memℓp_infty <| by
    obtain ⟨B,hB⟩ := hb.bddAbove_range
    exact ⟨B,forall_mem_range.mpr fun n => (h n).trans (hB ⟨n,rfl⟩)⟩⟩

theorem tendsto {ι : Type*} {l : Filter ι} {u : ι → lp E ∞} {v : lp E ∞}
    (hb : Tendsto b atTop (𝓝 0)) (hu : ∀ i n, ‖u i n‖ ≤ b n) (hv : ∀ n, ‖v n‖ ≤ b n)
    (h : ∀ n, Tendsto (fun i => u i n) l (𝓝 (v n))) :
    Tendsto u l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hb.eventually_lt_const
    (show 0 < ε/4 by linarith))
  filter_upwards [(eventually_all_finset (Finset.range m)).mpr
    (fun n _ => Metric.tendsto_nhds.mp (h n) _ (half_pos he))] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos he).le ?_) (half_lt_self he)
  intro n
  change ‖u i n - v n‖ ≤ _
  rcases lt_or_ge n m with hn|hn
  · rw [← dist_eq_norm]
    exact (hi n (Finset.mem_range.mpr hn)).le
  · exact (norm_sub_le _ _).trans (by linarith only [hu i n,hv n,hm n hn])

theorem compact [∀ n, ProperSpace (E n)] (hb : Tendsto b atTop (𝓝 0)) :
    IsCompact {u : lp E ∞ | ∀ n, ‖u n‖ ≤ b n} := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  let K := Set.pi univ (fun n => closedBall (0 : E n) (b n))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hh (i) : (u i : ∀ n, E n) ∈ K := by
    intro n _
    simpa only [mem_closedBall, dist_zero_right] using hu i n
  obtain ⟨v,hv,k,hk,h⟩ := hK.tendsto_subseq hh
  have hV (n) : ‖v n‖ ≤ b n := by
    simpa only [mem_closedBall, dist_zero_right] using hv n (mem_univ n)
  exact ⟨bounded hb hV,hV,k,hk,tendsto hb (fun j => hu (k j)) hV (tendsto_pi_nhds.mp h)⟩

end UniqueCFT.LpBox
end
