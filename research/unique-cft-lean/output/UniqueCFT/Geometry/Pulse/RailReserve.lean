module

public import UniqueCFT.Geometry.Pulse.RailCap
public import UniqueCFT.Geometry.Pulse.RailTail
public import UniqueCFT.Geometry.Wedge.Plane
import Mathlib.Tactic.Linarith

/-!
Reserve points in the two wedges and the common cap can be taken on
the horizontal plane. Each region reaches arbitrarily large radii in
its own direction, away from every fixed compact subset of spacetime.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


def PlaneReserve (V : Set Point) : Prop :=
  ∀ M : ℝ, ∃ z : ℂ, M < ‖z‖ ∧ plane z ∈ V

theorem PlaneReserve.nonempty {V : Set Point} (h : PlaneReserve V) : V.Nonempty :=
  let ⟨z, _, hz⟩ := h 0
  ⟨plane z, hz⟩

theorem PlaneReserve.spare {V : Set Point} (h : PlaneReserve V) (K : Set Point)
    (hK : IsCompact K) (_ : K ⊆ V) : ∃ p ∈ V, ∀ y ∈ K, spacelike y p := by
  obtain ⟨M,hM⟩ := shadow_compact_bound hK
  obtain ⟨z,hn,hz⟩ := h M
  exact ⟨plane z, hz, fun y hy => by_contra fun he => hn.not_ge (hM _ hy _ (mem_shadow.mpr he))⟩

theorem tails_reserve (ha : 0 < a) (L : ℝ) : PlaneReserve (tails a L) := by
  intro M
  let z : ℂ := ⟨max M (L + capWidth a (a / 2)) + 1, a / 2⟩
  refine ⟨z, ?_, ?_⟩
  · exact lt_of_lt_of_le ((le_max_left _ _).trans_lt (lt_add_one _))
      ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  · change z ∈ plane ⁻¹' develop (tailWindow a L)
    rw [plane_develop]
    exact ⟨half_pos ha, half_lt_self ha, Or.inr ((le_max_right _ _).trans_lt (lt_add_one _))⟩

namespace Rails

variable (s : Rails a L)

theorem g_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, -s.g x ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    s.g_cont.continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ Ioo 0 L
  · exact ((neg_le_abs _).trans (hM x (Ioo_subset_Icc_self hx))).trans (le_max_right _ _)
  rw [s.g_out _ hx, neg_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem upper_reserve : PlaneReserve s.upper := by
  obtain ⟨C,hC,h⟩ := s.g_bound
  intro M
  let z : ℂ := ⟨M + 1, -(C + 1)⟩
  refine ⟨z, (lt_add_one M).trans_le ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)), ?_⟩
  change reflect (plane z) ∈ region (-s.g)
  exact mem_region_of_bound (f := -s.g) h (by simp [z, reflect, plane]; linarith)
    (by simp [z, reflect, plane])

theorem lower_reserve : PlaneReserve s.lower := by
  obtain ⟨C,hC,h⟩ := s.k_bound
  intro M
  let z : ℂ := ⟨M + 1, C + a + 1⟩
  refine ⟨z, (lt_add_one M).trans_le ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)), ?_⟩
  change shiftRail a (plane z) ∈ region s.k
  apply mem_region_of_bound (M := C + a)
  · intro x
    linarith only [h x]
  · change 0 < C + a + 1 - a
    linarith
  · exact lt_add_one _

end Rails

end UniqueCFT.Geometry.Pulse
end
