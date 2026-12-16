module

public import UniqueCFT.Entropy.Inner.Polygon.IncrementBound
public import UniqueCFT.Entropy.Inner.Polygon.Label
public import UniqueCFT.Geometry.Polygon.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided finite increase in the corrected entropy of a rounded
square. Two successive extensions replace differentiation of the square
under simultaneous changes of perpendicular side lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {q r l u C M : ℝ}

theorem side_two (q r : ℝ) : side 2 q r = 2*(q-r) := by
  rw [side,turn,Nat.cast_ofNat,show π/2/2 = π/4 by ring,tan_pi_div_four,mul_one]

theorem rectangle_in_slab {L : Fin 2 → ℝ} (hr : 0 < r) (hq : r ≤ q)
    (h : L 1 = 2*(q-r)) : InSlab (body L r) (r-q) q (-(L 0)) 0 r :=
  ⟨fun _ hz => body_two_inner hr hq h hz,fun _ hz => body_two_outer h hz⟩

theorem rectangle_increment (hs : StripEntropy S M) (hf : FiniteRectangle S C)
    (hb : BddAbove (stripRate S '' Ioi 0)) (hr : 0 < r) (hq : r ≤ q)
    (hl : l ∈ Icc q (2*q)) (hu : 0 ≤ u) (hu' : u+r ≤ 4*q)
    {k : ℕ} (hk : k < 2) (hy : sideTable 2 k l u 1 = 2*(q-r)) :
    elongated S (partialBody 2 k l u r) u - elongated S (partialBody 2 k l u r) 0 -
      u * stripCeiling S ≤ rectangleCost S C q := by
  have hx : sideTable 2 k l u 0 = l := by simp [sideTable,hk]
  exact (rectangle_in_slab hr hq hy).increment_le hs hf hb (window_partial _ _ _ _ _)
    (open_body _ _) (convex_body _ _) (hr.trans_le hq)
    (by rw [zero_sub,neg_neg,hx]; exact hl) hr.le hu hu'

theorem square_increment (hs : StripEntropy S M) (hf : FiniteRectangle S C)
    (hb : BddAbove (stripRate S '' Ioi 0)) (hr : 0 < r) (hq : 8*r ≤ q) :
    polygonCost S 2 (4/3*q) r - polygonCost S 2 q r ≤
      rectangleCost S C q + rectangleCost S C (4/3*q) := by
  let L := 2*(q-r)
  let H := 2/3*q
  have hl : 0 ≤ L := by unfold L; linarith only [hr,hq]
  have hh : 0 ≤ H := by unfold H; linarith only [hr,hq]
  have h₀ := rectangle_increment (l := L) (u := H) (q := q) hs hf hb hr
    (by linarith only [hr,hq]) (by unfold L; constructor <;> linarith only [hr,hq])
    hh (by unfold H; linarith only [hr,hq]) (k := 0) (by decide) (by rfl)
  have h₁ := rectangle_increment (l := L) (u := H) (q := 4/3*q) hs hf hb hr
    (by linarith only [hr,hq]) (by unfold L; constructor <;> linarith only [hr,hq])
    hh (by unfold H; linarith only [hr,hq]) (k := 1) (by decide)
    (by change L + H = _; unfold L H; ring)
  have he := average_side_sum hs.translate 2 hl hh r
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  rw [polygonCost,polygonCost,side_two,side_two,Nat.cast_ofNat,
    show 2*(4/3*q-r) = L + H by unfold L H; ring]
  change average S (rounded 2 (L+H) r) - (2*(L+H)+π*r)*stripCeiling S -
    (average S (rounded 2 L r) - (2*L+π*r)*stripCeiling S) ≤ _
  linarith only [he,h₀,h₁]


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
