module

public import UniqueCFT.Geometry.Pulse.RailCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The exterior tails of the two fixed semicircular caps. The uniform
separation of the two rails gives a positive margin against either
planar tail, even for a large deformation of one rail.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


def capWidth (a u : ℝ) : ℝ := Real.sqrt (u * (a - u))

def tailWindow (a L : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ z.im < a ∧
    (z.re < -capWidth a z.im ∨ L + capWidth a z.im < z.re)}

def tails (a L : ℝ) : Set Point := develop (tailWindow a L)

@[fun_prop] theorem continuous_capWidth (a : ℝ) : Continuous (capWidth a) := by
  unfold capWidth
  fun_prop

theorem open_tailWindow (a L : ℝ) : IsOpen (tailWindow a L) := by
  simp only [tailWindow, ofPred_and, ofPred_or]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.union ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop (disch := skip)) (by fun_prop (disch := skip))

theorem open_tails (a L : ℝ) : IsOpen (tails a L) := isOpen_develop (open_tailWindow _ _)

variable {z : ℂ} {x : ℝ}

/-- The endpoint closer to the tail leaves a full square of the
semicircle chord in the horizontal squared distance. -/
theorem cap_margin (hz : z ∈ tailWindow a L) (hx : x ∈ Ioo 0 L) :
    ∃ e : ℝ, e ∉ Ioo 0 L ∧ (x - e) ^ 2 + z.im * (a - z.im) ≤ (z.re - x) ^ 2 := by
  have hc : 0 ≤ capWidth a z.im := Real.sqrt_nonneg _
  have he : capWidth a z.im ^ 2 = z.im * (a - z.im) :=
    Real.sq_sqrt (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.1.le))
  rcases hz.2.2 with hl | hr
  · refine ⟨0, by simp, ?_⟩
    have hy : 0 ≤ x + capWidth a z.im := add_nonneg hx.1.le hc
    have h := pow_le_pow_left₀ hy (show x + capWidth a z.im ≤ x - z.re by linarith) 2
    linarith only [h, he, mul_nonneg hx.1.le hc]
  · refine ⟨L, by simp, ?_⟩
    have hy := add_nonneg (sub_nonneg.mpr hx.2.le) hc
    have h := pow_le_pow_left₀ hy (show L - x + capWidth a z.im ≤ z.re - x by linarith) 2
    linarith only [h, he, mul_nonneg (sub_nonneg.mpr hx.2.le) hc]

namespace Rails

variable (s : Rails a L)

private theorem edge_margin (s : Rails a L) {x y : ℝ} (hy : y ∉ Ioo 0 L) :
    s.g x < a + (x - y) ^ 2 / a ∧ -( (x - y) ^ 2 / a) < s.k x := by
  obtain ⟨δ, hd, he⟩ := s.gap
  have hu := hd.trans_le (he x y)
  have hl := hd.trans_le (he y x)
  rw [s.k_out _ hy] at hu
  rw [s.g_out _ hy, sub_sq_comm] at hl
  constructor <;> linarith only [hu, hl]

theorem cap_upper (hz : z ∈ tailWindow a L) (x : ℝ) :
    spacelike (plane z) (0, x, s.g x) := by
  simp only [spacelike, plane, sub_zero]
  by_cases hx : x ∈ Ioo 0 L
  · obtain ⟨y, hy, hxy⟩ := cap_margin hz hx
    have hm := mul_lt_mul_of_pos_left (s.edge_margin (x := x) hy).1 hz.1
    have hd : z.im * ((x - y) ^ 2 / a) ≤ (x - y) ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ s.pos, mul_comm _ a]
      exact mul_le_mul_of_nonneg_right hz.2.1.le (sq_nonneg _)
    linarith only [hxy, hm, hd]
  rw [s.g_out _ hx, sub_zero]
  exact add_pos_of_pos_of_nonneg (mul_pos hz.1 hz.1) (sq_nonneg _)

theorem cap_lower (hz : z ∈ tailWindow a L) (x : ℝ) :
    spacelike (plane z) (a, x, s.k x) := by
  simp only [spacelike, plane]
  by_cases hx : x ∈ Ioo 0 L
  · obtain ⟨y, hy, hxy⟩ := cap_margin hz hx
    have hm := mul_lt_mul_of_pos_left (s.edge_margin (x := x) hy).2 (sub_pos.mpr hz.2.1)
    have hd : (a - z.im) * ((x - y) ^ 2 / a) ≤ (x - y) ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ s.pos, mul_comm _ a]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ hz.1.le) (sq_nonneg _)
    linarith only [hxy, hm, hd]
  rw [s.k_out _ hx]
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr hz.2.1.ne)) (sq_nonneg _)

theorem tails_inside : tails a L ⊆ s.channel := by
  have hu := develop_above (open_tailWindow a L) (fun _ hz => hz.1) (fun _ hz => s.cap_upper hz)
  have hl := develop_below (open_tailWindow a L) (fun _ hz => hz.2.1) (fun _ hz => s.cap_lower hz)
  intro p hp
  have hv : shiftRail 0 p ∈ region s.g := hu hp
  exact ⟨by simpa [shiftRail] using hv, hl hp⟩

variable {s}

theorem upper_tails (hp : p ∈ s.upper) (hq : q ∈ tails a L) : spacelike p q :=
  upper_channel hp (s.tails_inside hq)

theorem lower_tails (hp : p ∈ s.lower) (hq : q ∈ tails a L) : spacelike p q :=
  lower_channel hp (s.tails_inside hq)

end Rails

end UniqueCFT.Geometry.Pulse
end
