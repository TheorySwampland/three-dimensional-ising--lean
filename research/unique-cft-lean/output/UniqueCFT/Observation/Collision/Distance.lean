module

public import UniqueCFT.Observation.Collision.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric support after fixing the removed labels

All remaining labels are outside the conditioning box. The additional
witnesses also lie in smaller balls centered at the first removed point.
The enlarged windows depend only on the branch and that center.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Geometry

variable {X : Type*} [PseudoMetricSpace X] {N n : ℕ}
    {x : Fin n → X} {i j k q a : Fin n} {l : Fin 4 → Fin n}
    {b : Branch N} (g : Geometry)

/-- Minimum distance from the first removed point, in each case. The
counterterm does not require a hole. -/
def hole : Branch N → ℝ
  | .single => g.s.l / (g.A * (g.A + 1))
  | .cancellation _ => 0
  | .pair _ => g.s.l / (2 * g.A)
  | .crowdedPair _ u => g.s.width u / 4
  | .crowdedSingle d => g.s.width d / 2
  | .triple _ _ => g.s.l
  | .crowdedTriple _ _ t => g.s.width t / 2

/-- Fixed enlargement factor for a witness window. -/
def enlargement : ℝ := (g.A + 1) ^ 2

theorem enlargement_one : 1 ≤ g.enlargement := by
  unfold enlargement
  nlinarith [g.large]

private theorem outer_pair_dist (hd : g.small (dist (x i) (x j)))
    (h : g.outerPair x i j) (hi : a ≠ i) (hj : a ≠ j) :
    g.s.l / (2 * g.A) ≤ dist (x i) (x a) := by
  have hA := g.A_pos
  have htri := dist_triangle (x j) (x i) (x a)
  rw [dist_comm (x j) (x i)] at htri
  have h₀ := (h a hi hj).trans (mul_le_mul_of_nonneg_left htri hA.le)
  have h₁ : 2 * g.A * dist (x i) (x j) < g.s.l := by
    refine lt_of_le_of_lt ?_ hd
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [g.large]) dist_nonneg
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem half_dist (h : g.isolated x i j) (hk : Third x i j k) :
    2 * dist (x i) (x j) ≤ dist (x j) (x k) :=
  (mul_le_mul_of_nonneg_right (show 2 ≤ g.A by linarith [g.large]) dist_nonneg).trans
    (h.2.2 k hk.1 hk.2.1).2.le

private theorem inner_pair_dist (h : g.isolated x i j) (hk : Third x i j k)
    {r : ℝ} (hr : r / 2 < dist (x j) (x k)) (hi : a ≠ i) (hj : a ≠ j) :
    r / 4 ≤ dist (x i) (x a) := by
  have htri := dist_triangle (x j) (x i) (x a)
  rw [dist_comm (x j) (x i)] at htri
  linarith [g.half_dist h hk, hk.2.2 a hi hj]

theorem remaining_dist (h : g.legal x (l 0) (l 1) (l 2) (l 3) b)
    (ha : ∀ i, a ≠ b.fixed l i) : g.hole b ≤ dist (x (l 0)) (x a) := by
  cases b with
  | single =>
    have hi : a ≠ l 0 := ha (0 : Fin 1)
    rw [hole, div_le_iff₀ (mul_pos g.A_pos (by linarith [g.A_pos])), mul_comm, mul_assoc]
    exact not_lt.mp (h a hi)
  | cancellation => exact dist_nonneg
  | pair =>
    exact g.outer_pair_dist h.1.2.1 h.2.1 (ha (0 : Fin 2)) (ha (1 : Fin 2))
  | crowdedPair =>
    exact g.inner_pair_dist h.2.2.1 h.1.2.2.1 h.2.2.2.2.1
      (ha (0 : Fin 2)) (ha (1 : Fin 2))
  | crowdedSingle =>
    exact h.2.2.2.1.le.trans (h.1.1.2 a (ha (0 : Fin 1)))
  | triple =>
    exact h.2.1 a (ha (0 : Fin 3)) (ha (1 : Fin 3)) (ha (2 : Fin 3))
  | crowdedTriple =>
    exact h.2.2.2.2.2.2.1.le.trans (h.2.1.2.2.2 a
      (ha (0 : Fin 3)) (ha (1 : Fin 3)) (ha (2 : Fin 3)))

private theorem pair_witness_dist (h : g.cluster x i j k) (hc : g.crowded x i j k q)
    (hp : g.isolated x i j) {r : ℝ} (hr : dist (x j) (x k) ≤ r) (ha : a ∈ ({k,q} : Finset _)) :
    dist (x i) (x a) ≤ g.enlargement * r := by
  have h₀ := g.half_dist hp h.2.2.1
  have hd : dist (x i) (x j) ≤ dist (x j) (x k) := by
    linarith [dist_nonneg (x := x i) (y := x j)]
  have hA : g.A ≤ g.enlargement := by unfold enlargement; nlinarith [g.large]
  have hr₀ := dist_nonneg.trans hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · refine (dist_triangle (x i) (x j) _).trans ?_
    linarith [mul_le_mul_of_nonneg_right (show 2 ≤ g.enlargement by
      linarith [g.large]) hr₀]
  · exact hc.2.le.trans (mul_le_mul hA (max_le (hd.trans hr) hr)
      (le_max_of_le_left dist_nonneg) (zero_le_one.trans g.enlargement_one))

private theorem single_witness_dist (h : g.cluster x i j k) (hc : g.crowded x i j k q)
    (hp : ¬g.isolated x i j) {r : ℝ} (hr : dist (x i) (x j) ≤ r)
    (ha : a ∈ ({j,k,q} : Finset _)) : dist (x i) (x a) ≤ g.enlargement * r := by
  have ht := g.near_third_le h.1 h.2.1 h.2.2.1 hp
  have hr₀ := dist_nonneg.trans hr
  have hk := ht.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ g.A + 1 by linarith [g.large]))
  have hj := (hr.trans (le_mul_of_one_le_left hr₀
    (show 1 ≤ g.A + 1 by linarith [g.large])))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact hr.trans (le_mul_of_one_le_left hr₀ g.enlargement_one)
  · refine (dist_triangle (x i) (x j) _).trans ?_
    have he : g.A + 2 ≤ g.enlargement := by unfold enlargement; nlinarith [g.large]
    linarith [mul_le_mul_of_nonneg_right he hr₀]
  · refine hc.2.le.trans ((mul_le_mul_of_nonneg_left (max_le hj hk) g.A_pos.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold enlargement; nlinarith [g.large]) hr₀

theorem witness_dist (h : g.legal x (l 0) (l 1) (l 2) (l 3) b)
    (ha : a ∈ b.witness l) :
    dist (x (l 0)) (x a) ≤ g.enlargement * g.s.nearWidth b := by
  cases b with
  | crowdedPair => exact g.pair_witness_dist h.1 h.2.1 h.2.2.1 h.2.2.2.2.2 ha
  | crowdedSingle => exact g.single_witness_dist h.1 h.2.1 h.2.2.1 h.2.2.2.2 ha
  | crowdedTriple =>
    have he : a = l 3 := Finset.mem_singleton.mp ha
    rw [he]
    exact h.2.2.2.2.2.2.2.trans
      (le_mul_of_one_le_left (g.s.width_pos _).le g.enlargement_one)
  | _ => exact (Finset.notMem_empty _ ha).elim

end UniqueCFT.Observation.Collision.Geometry
end
