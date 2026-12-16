module

public import UniqueCFT.Analysis.Quadrature.Cube
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! A common limit of regular three-dimensional grid averages, with
an explicit fourth-order error uniform over the offsets. Two grid
sizes are compared by averaging over both in either order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {M : ℝ} {N K : ℕ}

theorem grid_comm (N K : ℕ) (f : Point → E) (x : Point) :
    grid K (grid N f) x = grid N (grid K f) x := by
  rw [grid,grid]
  simp only [grid]
  rw [avg_comm (fun a : Fin 3 → Fin K => fun b : Fin 3 → Fin N => f (x + node a + node b))]
  simp only [add_right_comm x]

theorem AlongAxes.compare_extra (hf : AlongAxes f M) (hN : 0 < N) (hK : 0 < K)
    (x y : Point) : ‖grid N f x - grid K (grid N f) y‖ ≤ 3*M/(N:ℝ)^4 := by
  let : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  change ‖grid N f x - avg (fun a : Fin 3 → Fin K => grid N f (y + node a))‖ ≤ _
  rw [← avg_const (ι := Fin 3 → Fin K) (grid N f x)]
  exact norm_avg_sub_le fun _ => hf.grid_diff hN x _

theorem AlongAxes.compare (hf : AlongAxes f M) (hN : 0 < N) (hK : 0 < K)
    (x y : Point) :
    ‖grid N f x - grid K f y‖ ≤ 3*M/(N:ℝ)^4 + 3*M/(K:ℝ)^4 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (grid K (grid N f) 0) _).trans
  refine add_le_add (hf.compare_extra hN hK x _) ?_
  rw [norm_sub_rev,grid_comm]
  exact hf.compare_extra hK hN y _

theorem tendsto_error (M : ℝ) : Tendsto (fun n : ℕ => 3*M/(n:ℝ)^4) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (show 4 ≠ (0:ℕ) by decide)).comp tendsto_natCast_atTop_atTop)

theorem AlongAxes.cauchy (hf : AlongAxes f M) (x : ℕ → Point) :
    CauchySeq fun n => grid n f (x n) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_error M).eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨n,fun a ha b hb => ?_⟩
  rw [dist_eq_norm]
  exact (hf.compare (hn a ha).1 (hn b hb).1 _ _).trans_lt
    (add_halves ε ▸ add_lt_add (hn a ha).2 (hn b hb).2)

theorem grid_eq (N : ℕ) (f : Point → E) (ξ : Point) :
    grid N f (fun i => ξ i / N) =
      ((N:ℝ)^3)⁻¹ • ∑ j : Fin 3 → Fin N, f (fun i => ((j i).val + ξ i)/N) := by
  rw [grid,avg,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg f
  funext i
  simp only [Pi.add_apply,node,add_div,add_comm]

variable [CompleteSpace E]

theorem AlongAxes.exists_grid_limit (hf : AlongAxes f M) :
    ∃ z : E, ∀ N : ℕ, 0 < N → ∀ x : Point, ‖grid N f x - z‖ ≤ 3*M/(N:ℝ)^4 := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hf.cauchy fun _ => 0)
  refine ⟨z,fun N hN x => ?_⟩
  have he := (tendsto_const_nhds (x := 3*M/(N:ℝ)^4)).add (tendsto_error M)
  rw [add_zero] at he
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := grid N f x)).sub hz).norm he
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact hf.compare hN hk x _

theorem AlongAxes.exists_average (hf : AlongAxes f M) :
    ∃ z : E, ∀ N : ℕ, 0 < N → ∀ ξ : Point,
      ‖((N:ℝ)^3)⁻¹ • (∑ j : Fin 3 → Fin N, f (fun i => ((j i).val + ξ i)/N)) - z‖ ≤
        3*M/(N:ℝ)^4 := by
  obtain ⟨z,hz⟩ := hf.exists_grid_limit
  refine ⟨z,fun N hN ξ => ?_⟩
  rw [← grid_eq]
  exact hz _ hN _

end UniqueCFT.Rigidity.Quadrature
end
