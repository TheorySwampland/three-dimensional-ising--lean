module

public import UniqueCFT.Lattice.Report.Choice
import Mathlib.Tactic.Ring

/-! A small deviation of the full row about its label average controls
the posterior under every exterior likelihood with a fixed ratio bound.
The likelihood can be arbitrarily small overall. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]

theorem Law.distance_tilt (p : Law X) {u : X → ℝ} (h : ∀ x, 0 < u x) :
    p.distance (p.tilt u h) * p.mean u = p.mean (fun x => |u x - p.mean u|) := by
  have hm := p.mean_pos h
  rw [Law.distance, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  change |p.mass x - p.mass x * u x / p.mean u| * p.mean u = _
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, sub_mul, div_mul_cancel₀ _ hm.ne',
    ← mul_sub, abs_mul, abs_of_pos (p.positive _), abs_sub_comm]

theorem Law.distance_triangle (p q r : Law X) :
    p.distance r ≤ p.distance q + q.distance r := by
  rw [Law.distance, Law.distance, Law.distance, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

theorem Law.distance_symm (p q : Law X) : p.distance q = q.distance p :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- Conditional expectation of a nonnegative exterior likelihood. -/
def pull (q : Law Y) (W : X × Y → ℝ) (w : Y → ℝ) (x : X) : ℝ :=
  q.mean (fun y => W (x, y) * w y)

namespace StochasticRows

variable {q : Law Y} {W : X × Y → ℝ} {C : ℝ} {w : Y → ℝ} (h : StochasticRows q W)

include h

omit [Fintype X] in
theorem pull_constant (x : X) (b : ℝ) : pull q W (fun _ => b) x = b := by
  rw [pull, q.mean_mul_const, h.normalized, one_mul]

omit [Fintype X] in
theorem pull_ratio (hw : ∀ y z, w y ≤ C * w z) (y : Y) (x : X) :
    w y ≤ C * pull q W w x := by
  rw [← h.pull_constant x (w y), pull, pull, ← q.mean_const_mul]
  apply q.mean_mono
  intro z
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hw _ _) (h.nonneg _)

omit [Fintype X] in
theorem pull_positive (hc : 0 < C) (hw : ∀ y z, w y ≤ C * w z)
    (hp : ∀ y, 0 < w y) (x : X) : 0 < pull q W w x := by
  obtain ⟨y⟩ := q.nonempty
  exact pos_of_mul_pos_right ((hp y).trans_le (h.pull_ratio hw y x)) hc.le

/-- A single comparison with the unconditioned label posterior costs
at most the common odds bound times its row deviation. -/
theorem distance_pull (p : Law X) (T : X → Law A) (a : A) (hc : 0 < C)
    (hw : ∀ y z, w y ≤ C * w z) (hp : ∀ y, 0 < w y) :
    (p.posterior T a).distance
        ((p.posterior T a).tilt (pull q W w) (h.pull_positive hc hw hp)) ≤
      C * loss p q T W a := by
  let r := p.posterior T a
  let L := pull q W w
  let g := fun x y => |W (x, y) - r.mean (fun z => W (z, y))|
  have hpos : 0 < r.mean L := r.mean_pos (h.pull_positive hc hw hp)
  have hmax (y : Y) : w y ≤ C * r.mean L := by
    rw [← r.mean_const_mul]
    exact r.le_mean (h.pull_ratio hw y)
  have hdev (x : X) : |L x - r.mean L| ≤ C * r.mean L * q.mean (g x) := by
    have he : r.mean L = q.mean (fun y => r.mean (fun z => W (z, y)) * w y) := by
      simp_rw [← r.mean_mul_const]
      exact r.mean_comm q (fun z y => W (z, y) * w y)
    conv_lhs => rw [he]
    rw [show L x = q.mean (fun y => W (x, y) * w y) from rfl, ← q.mean_sub]
    refine (q.abs_mean_le _).trans ?_
    rw [← q.mean_const_mul]
    apply q.mean_mono
    intro y
    rw [← sub_mul, abs_mul, abs_of_pos (hp y), mul_comm _ (g x y)]
    exact mul_le_mul_of_nonneg_left (hmax y) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  rw [Law.distance_tilt]
  have hle := r.mean_mono hdev
  rw [r.mean_const_mul, r.mean_comm q g] at hle
  exact hle.trans_eq (mul_right_comm _ _ _)

end StochasticRows
end UniqueCFT.Report
end
