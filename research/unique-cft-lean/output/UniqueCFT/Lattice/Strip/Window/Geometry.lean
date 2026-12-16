module

public import UniqueCFT.Lattice.Strip.Window.Control
public import UniqueCFT.Entropy.Partition.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two parallel rectangular windows and a fixed physical margin.

The pair is specified before choosing any lattice spacing. The same
rotation and displacement are used on both sides. Scaling acts on all
endpoints, so the inclusion tests also work at nonintegral scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

/-- A pair of open rectangles. The lower rectangle has upper left corner
`(x,y)`, and the upper rectangle begins a distance `gap` above it. -/
structure Panels where
  x : ℝ
  y : ℝ
  depth : ℝ
  length : ℝ
  gap : ℝ
  depth_pos : 0 < depth
  length_pos : 0 < length
  gap_pos : 0 < gap

namespace Panels

/-- Positive slack on every edge of both rectangles. -/
def Inside (p q : Panels) : Prop :=
  q.x < p.x ∧ p.x + p.length < q.x + q.length ∧
    q.y - q.depth < p.y - p.depth ∧ p.y < q.y ∧ q.y + q.gap < p.y + p.gap ∧
    p.y + p.gap + p.depth < q.y + q.gap + q.depth

variable (p : Panels)

def grow (ε : ℝ) (he : 0 < ε) (hg : 2 * ε < p.gap) : Panels where
  x := p.x - ε
  y := p.y + ε
  depth := p.depth + 2 * ε
  length := p.length + 2 * ε
  gap := p.gap - 2 * ε
  depth_pos := add_pos p.depth_pos (by positivity)
  length_pos := add_pos p.length_pos (by positivity)
  gap_pos := sub_pos.mpr hg

theorem inside_grow {ε : ℝ} (he : 0 < ε) (hg : 2 * ε < p.gap) :
    p.Inside (p.grow ε he hg) := by
  simp only [Inside, grow]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

def first (s : ℝ) : Set ℂ := {z | s * (p.y - p.depth) < z.im ∧ z.im < s * p.y ∧
  s * p.x < z.re ∧ z.re < s * (p.x + p.length)}

def second (s : ℝ) : Set ℂ := {z | s * (p.y + p.gap) < z.im ∧
  z.im < s * (p.y + p.gap + p.depth) ∧ s * p.x < z.re ∧ z.re < s * (p.x + p.length)}

private theorem rectangle_window (a b c d : ℝ) :
    Window {z : ℂ | c < z.im ∧ z.im < d ∧ a < z.re ∧ z.re < b} := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))).measurableSet,
    (window_strip (max (-c) d) a b).bounded.subset ?_⟩
  rintro z ⟨hc, hd, hx⟩
  exact ⟨abs_lt.mpr ⟨by linarith [le_max_left (-c) d], hd.trans_le (le_max_right _ _)⟩, hx⟩

theorem first_window (s : ℝ) : Window (p.first s) := rectangle_window _ _ _ _
theorem second_window (s : ℝ) : Window (p.second s) := rectangle_window _ _ _ _

theorem disjoint (ω : Circle × ℂ) (s : ℝ) :
    Disjoint (sites ω (p.first s)) (sites ω (p.second s)) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨h₁, h₂, hx, hy⟩ := (mem_sites (p.first_window s).bounded).mp hi
  have h₃ := ((mem_sites (p.second_window s).bounded).mp hj).1
  have hs : 0 < s := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h p.length_pos.le, hx, hy]
  linarith only [h₂, h₃, mul_pos hs p.gap_pos]

def sample (ω : Circle × ℂ) (s : ℝ) : Pair :=
  ⟨sites ω (p.first s), sites ω (p.second s), p.disjoint ω s⟩

theorem separated (ω : Circle × ℂ) {s d₀ : ℝ} (hs : 0 < s) (hd : d₀ ≤ s * p.gap) :
    (p.sample ω s).Separated d₀ ((p.length + p.depth) / p.gap) := by
  have hl := mul_pos hs p.length_pos
  have ht := mul_pos hs p.depth_pos
  refine ⟨ω, s * p.x, s * (p.y - p.depth), s * p.length, s * p.depth, s * p.gap, hl.le, ht.le,
    hl.trans_le (le_max_left _ _), mul_pos hs p.gap_pos, hd, ?_, ?_, ?_⟩
  · rw [← mul_div_mul_left (p.length + p.depth) p.gap hs.ne', mul_add]
    exact div_le_div_of_nonneg_right
      (max_le (le_add_of_nonneg_right ht.le) (le_add_of_nonneg_left hl.le))
      (mul_nonneg hs.le p.gap_pos.le)
  · intro i hi
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_sites (p.first_window s).bounded).mp hi
    exact ⟨h₃.le, by linarith, h₁.le, by linarith⟩
  · intro i hi
    have h₁ := ((mem_sites (p.second_window s).bounded).mp hi).1
    exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem controlled (ν : CriticalState) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (ω : ℕ → Circle × ℂ) :
    ∃ C, Controlled (fun n => p.sample (ω n) (N n)) C := by
  refine exists_controlled ν (R := (p.length + p.depth) / p.gap) fun d₀ _ => ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const p.gap_pos).eventually (eventually_ge_atTop d₀)] with n hn hd
  exact p.separated (ω n) hn hd

theorem sample_bound (ν : CriticalState) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ ω : Circle × ℂ, (p.sample ω (N n)).cost ν ≤ M := by
  obtain ⟨C, d₀, hC, _, h⟩ := exists_planeRectangleDomination ν
  refine ⟨C * (1 + (p.length + p.depth) / p.gap), ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const p.gap_pos).eventually (eventually_ge_atTop d₀)] with n hn hd
  exact fun ω => (p.separated ω hn hd).cost_le ν hC.le h

theorem integrable (ν : CriticalState) (s : ℝ) :
    Integrable (fun ω => (p.sample ω s).cost ν) Sweep.law :=
  (Partition.sampleInfo_average (planeEntropy_empty ν) (p.first_window s) (p.second_window s)).1

end Panels

end UniqueCFT.StripWindow
end
