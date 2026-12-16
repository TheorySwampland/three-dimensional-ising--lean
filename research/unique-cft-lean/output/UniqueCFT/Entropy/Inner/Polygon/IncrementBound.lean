module

public import UniqueCFT.Entropy.Inner.Polygon.InSlab
public import UniqueCFT.Entropy.Inner.Polygon.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The horizontal increment above the strip ceiling is bounded by
a finite rectangular comparison and one ordinary arm. The reduction
is uniform in both cap thickness and the extension length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {A : Set ℂ} {c q a b d u C M : ℝ}

theorem InSlab.height (h : InSlab A c q a b d) (hab : a < b) :
    Complex.im '' A = Ioo (c-q) (c+q) := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨z,hz,rfl⟩
    exact ⟨(h.outer hz).1,(h.outer hz).2.1⟩
  · rintro y ⟨hy,hz⟩
    obtain ⟨x,hx,hx'⟩ := exists_between hab
    exact ⟨⟨x,y⟩,h.core ⟨hy,hz,hx,hx'⟩,rfl⟩

theorem InSlab.increment_le (h : InSlab A c q a b d) (hs : StripEntropy S M)
    (hf : FiniteRectangle S C) (hb : BddAbove (stripRate S '' Ioi 0))
    (hw : Window A) (ho : IsOpen A) (hc : Convex ℝ A)
    (hq : 0 < q) (hl : b-a ∈ Icc q (2*q)) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hu' : u+d ≤ 4*q) :
    elongated S A u - elongated S A 0 - u * stripCeiling S ≤ rectangleCost S C q := by
  have hab := sub_pos.mp (hq.trans_le hl.1)
  have ht := tendsto_elongated hs hw ho (h.height hab) hq.le
  have hr := tendsto_cost_increment (elongated_concave hs hw ho hc) ht hu
  have hle : elongated S A u - elongated S A 0 - u * stripRate S (2*q) ≤
      rectangleCost S C q := by
    apply le_of_tendsto (hr.const_sub (elongated S A u - elongated S A 0))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    exact (h.extensionGap_le hs.submod hs.translate hw ho hc hab hd hu hv).trans
      (hf.long hs.submod hs.translate hs.nonneg hq hl ⟨add_nonneg hu hd,hu'⟩ (add_nonneg hv hd))
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (stripGap_nonneg hb (mul_pos two_pos hq))) hu) _) hle

theorem rectangleCost_nonneg (h : StripEntropy S M) (hC : 0 ≤ C) (hq : 0 < q) :
    0 ≤ rectangleCost S C q :=
  add_nonneg (mul_nonneg hC (add_nonneg zero_le_one
    (excess_nonneg h.submod h.translate h.nonneg _ (by positivity))))
    (excess_nonneg h.submod h.translate h.nonneg _ (by positivity))


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
