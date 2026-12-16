module

public import UniqueCFT.Lattice.Report.Speed.Update
import Mathlib.Tactic.Linarith

/-! Joint control of output log ratios when both the fine law and
the normalization gain change. The actual gains need not arise from
the finite calibration formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t n m l r : ℕ} {W : Allowed P s} {U : Allowed P t}
    {Y : Allowed P (s*n)} {Z : Allowed P (t*n)}
    {a : P.menu.A} {δ ε u v : ℝ} {i : P.menu.I} {hn : 0 < n}

namespace Allowed.Follows

theorem moving_dist (hy : W.Follows Y hn u) (hz : U.Follows Z hn v)
    (hY : Y.slot = i) (hZ : Z.slot = i)
    {j : ℕ} (hS : (surround j).biUnion (Seam.cell n) ⊆ Seam.cell m 0)
    (hs : Shield ν r ε) (he : ε ≤ 1/2) (hl : 0 < l) (hm : m ≤ l)
    (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (c : P.menu.A) (x : Site → P.menu.A) :
    dist (Y.q c x) (Z.q c x) ≤ 4 * (P.tail j / (P.menu.floor / 2)) +
      8*ε + 4 * (buffer r l).card * δ +
      2 * (surround j).card * ((P.menu.rule i).gainCost * dist u v) := by
  have ht := hy.log_record_dist hz hY hZ hS (log_table_dist hs he hl hm h)
  have hd := (dist_sub_sub_le _ _ _ _).trans
    (add_le_add (ht (Function.update x 0 (x 0))) (ht (Function.update x 0 c)))
  refine (dist_triangle4 _ (Y.finiteQ j c x) (Z.finiteQ j c x) _).trans ?_
  rw [dist_comm (Y.q c x)]
  exact (add_le_add (add_le_add (Y.finiteQ_error j c x) hd) (Z.finiteQ_error j c x)).trans_eq
    (by ring)

theorem moving_uniform (n : ℕ) (i : P.menu.I) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t}
      {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n} {a : P.menu.A} {u v : ℝ},
      W.Follows Y hn u → U.Follows Z hn v → Y.slot = i → Z.slot = i →
      (∀ x, dist (W.q a x) (U.q a x) ≤ δ) → dist u v ≤ δ →
      ∀ c x, dist (Y.q c x) (Z.q c x) < ε := by
  have htail := P.tendsto_tail.div_const (P.menu.floor / 2)
  rw [zero_div] at htail
  obtain ⟨j,hj⟩ := (htail.eventually_lt_const (show (0:ℝ) < ε/12 by positivity)).exists
  obtain ⟨m,hm⟩ := central_covers ((surround j).biUnion (Seam.cell n))
  let η := min (1/2) (ε/24)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨r,_,hr⟩ := exists_shield ν hη
  let A := 4 * ((buffer r (m+1)).card:ℝ)
  let B := 2 * ((surround j).card:ℝ) * (P.menu.rule i).gainCost
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := mul_nonneg (by positivity) ((P.menu.rule i).gainCost_nonneg P.menu.pos)
  let δ := ε / 3 / (A+B+1)
  have hd : 0 < δ := div_pos (by positivity) (by positivity)
  have he : (A+B+1) * δ = ε / 3 := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s t W U Y Z hn a u v hy hz hY hZ h hv c x
  apply (hy.moving_dist hz hY hZ hm hr (min_le_left _ _) (Nat.succ_pos m)
    (Nat.le_succ m) h c x).trans_lt
  rw [← mul_assoc (2 * ((surround j).card:ℝ))]
  change 4 * (P.tail j / (P.menu.floor / 2)) + 8 * η + A * δ + B * dist u v < ε
  have hη' : η ≤ ε/24 := min_le_right _ _
  linarith only [hj,hη',he,hd,mul_le_mul_of_nonneg_left hv hb]

end Allowed.Follows
end UniqueCFT.Report
end
