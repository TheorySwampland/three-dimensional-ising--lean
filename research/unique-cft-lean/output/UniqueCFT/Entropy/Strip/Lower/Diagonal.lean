module

public import UniqueCFT.Entropy.Strip.Lower.Rectangle
public import UniqueCFT.Entropy.Strip.Lower.Convex

/-! Diagonal exhaustion of the continuum rectangles. The depth can
increase arbitrarily subject to the subquadratic bound, and the
longitudinal length need only be asymptotic to the reference length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

open Real

variable {J : ℝ → ℝ → ℝ → ℝ} {C z : ℝ}
    {α : Type*} {l : Filter α} {D L : α → ℝ}

private theorem gap_ratio (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0)) :
    Tendsto (fun x => √(max (D x) (L x)) / L x) l (𝓝 0) := by
  have ht := (hs.max (tendsto_const_nhds.div_atTop hL :
    Tendsto (fun x => 1 / L x) l (𝓝 0))).sqrt
  rw [max_self, sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
  have h₁ : 1 / L x = L x / L x ^ 2 := by field_simp
  have h₂ : max (D x / L x ^ 2) (L x / L x ^ 2) = max (D x) (L x) / L x ^ 2 := by
    rcases le_total (D x) (L x) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (sq_nonneg _))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (sq_nonneg _))]
  have hm : 0 < max (D x) (L x) := hx.trans_le (le_max_right _ _)
  rw [h₁, h₂, sqrt_div hm.le, sqrt_sq hx.le]

/-- An upper envelope controls every subquadratic diagonal. -/
theorem RectangleEnvelope.diagonal_upper {i : ℝ → ℝ} (h : RectangleEnvelope J i C)
    (hz : 0 < z) (hD : Tendsto D l atTop) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0)) {a : ℝ} (ha : i z < a) :
    ∀ᶠ x in l, J (D x) (L x) z / L x < a := by
  have ht := gap_ratio hL hs
  have h₃ : Tendsto (fun x => 3 / L x) l (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hu := ((ht.const_add 1).const_mul (i z)).add
    ((h₃.add ht).const_mul (2*C))
  rw [add_zero, mul_one, add_zero, mul_zero, add_zero] at hu
  filter_upwards [hD.eventually (eventually_gt_atTop 0), hL.eventually (eventually_gt_atTop 0),
    hu.eventually_lt_const ha] with x hd hl hx
  have hm : 0 < max (D x) (L x) := hl.trans_le (le_max_right _ _)
  have he := h _ _ _ _ hd hl hz (sqrt_pos.mpr hm)
  have hg : max (D x) (L x) / √(max (D x) (L x)) = √(max (D x) (L x)) := by
    rw [div_eq_iff (sqrt_pos.mpr hm).ne', ← sq, sq_sqrt hm.le]
  rw [hg] at he
  refine (div_le_div_of_nonneg_right he hl.le).trans_lt (lt_of_eq_of_lt ?_ hx)
  field_simp

theorem RectangleLaw.diagonal (h : RectangleLaw J C) (hz : 0 < z)
    (hD : Tendsto D l atTop) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0)) :
    Tendsto (fun x => J (D x) (L x) z / L x) l (𝓝 (rectangleRate J z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨E, hE, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((h.depth_limit hz).eventually_const_lt ha)).exists
    filter_upwards [hD.eventually (eventually_ge_atTop E), hL.eventually (eventually_gt_atTop 0),
      ((h.length_limit hE hz).comp hL).eventually_const_lt he] with x hx hl hb
    exact hb.trans_le (div_le_div_of_nonneg_right (h.mono _ _ _ _ _ hE hx hl.le le_rfl hz) hl.le)
  · exact fun _ ha => h.bounds.2.diagonal_upper hz hD hL hs ha

theorem RectangleLaw.square (h : RectangleLaw J C) (hz : 0 < z) :
    Tendsto (fun L : ℝ => J L L z / L) atTop (𝓝 (rectangleRate J z)) := by
  refine h.diagonal hz tendsto_id tendsto_id ?_
  refine (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  field_simp

/-- Rescaling by a nearby reference length does not alter the rate. -/
theorem RectangleLaw.diagonal_rescale (h : RectangleLaw J C) (hz : 0 < z)
    (hD : Tendsto D l atTop) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0))
    {T : α → ℝ} (ht : Tendsto (fun x => L x / T x) l (𝓝 1)) :
    Tendsto (fun x => J (D x) (L x) z / T x) l (𝓝 (rectangleRate J z)) := by
  have hh := (h.diagonal hz hD hL hs).mul ht
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
  rw [← mul_div_assoc, div_mul_cancel₀ _ hx.ne']

end UniqueCFT.Entropy.Sweep
end
