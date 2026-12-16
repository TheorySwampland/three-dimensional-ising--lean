module

public import UniqueCFT.Entropy.Inner.Polygon.Cost
import UniqueCFT.Entropy.Inner.Polar
public import UniqueCFT.Geometry.Polygon.Support
public import UniqueCFT.Geometry.Polygon.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the regular polygon in the coordinates of the physical cap.
The whole top tube is contained in the rounding. For the first turn
of the polygon, the cap lies on their common boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {r l v θ s : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem window_rounded (n : ℕ) (l r : ℝ) : Window (rounded n l r) :=
  window_swept r (compact_core n l).isBounded

theorem tube_subset_rounded (hn : 0 < n) (hl : 0 ≤ l) (r : ℝ) :
    tube r (-l) 0 ⊆ rounded n l r := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := (mem_tube_iff_exists (neg_nonpos.mpr hl)).mp hz
  refine mem_rounded.mpr ⟨x, top_segment hn hx, ?_⟩
  rwa [dist_eq_norm]

theorem capPoint_normal (r θ : ℝ) :
    capPoint r 0 θ = asComplex (r • normal θ) := by
  apply Complex.ext <;> simp [capPoint, asComplex, normal]

theorem capPoint_frontier (hn : 0 < n) (hl : 0 ≤ l) (hr : 0 < r)
    (hθ : θ ∈ Icc 0 (turn n)) :
    capPoint r 0 θ ∈ frontier (rounded n l r) := by
  rw [frontier, (open_rounded _ _ _).interior_eq]
  refine ⟨closure_mono (ball_subset hn hl r) ?_, ?_⟩
  · rw [closure_ball _ hr.ne', mem_closedBall, dist_zero_right]
    have he := radiusAt_capPoint hr 0 θ
    simp only [radiusAt, Complex.ofReal_zero, sub_zero] at he
    exact he.le
  · rw [capPoint_normal]
    exact arc_outside hθ _ _

/-- Moving the cap point to the right keeps it outside the original
polygon, even on the boundary rays of its first turn. -/
theorem capPoint_outside (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n))
    (hs : 0 ≤ s) (l r : ℝ) : capPoint r s θ ∉ rounded n l r := by
  intro hz
  have he := support_rounded hθ hz
  have hh := support_normal r θ
  rw [← capPoint_normal, support_apply, capPoint_re, capPoint_im] at hh
  rw [support_apply, capPoint_re, capPoint_im] at he
  have hp := sin_nonneg_of_nonneg_of_le_pi hθ.1
    (hθ.2.trans ((turn_half hn).2.trans (half_le_self pi_pos.le)))
  linarith only [he, hh, mul_nonneg hp hs]

theorem capPoint_outside_reach (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n)) (l r : ℝ) :
    capPoint r 0 θ ∉ leftReach (rounded n l r) := by
  rintro ⟨t,ht,hz⟩
  apply capPoint_outside hn hθ (neg_nonneg.mpr ht) l r
  rwa [sub_eq_add_neg, add_comm, ← Complex.ofReal_neg, capPoint_add, zero_add] at hz

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
