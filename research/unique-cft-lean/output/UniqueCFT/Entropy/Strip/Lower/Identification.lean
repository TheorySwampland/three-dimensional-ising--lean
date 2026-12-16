module

public import UniqueCFT.Entropy.Strip.Lower.Exhaustion
public import UniqueCFT.Entropy.Strip.Lower.Diagonal

/-! Identification of the canonical reading with the square-window
rate and its general diagonal version. Only finite-window comparisons
are used on the continuum side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d w : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ}

namespace StripEntropy

theorem canonical_envelope (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hu : FixedRectangles S J N) :
    RectangleEnvelope J (canonicalRate J) C := by
  intro D W z g hD hW hz hg
  rw [h.canonicalRate_eq he hp hc hm hC hN hz hu le_rfl]
  exact h.score_envelope he hp hm hN hu le_rfl D W z g hD hW hz hg

theorem canonical_bounds (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) : 0 ≤ canonicalRate J w ∧ canonicalRate J w ≤ C/w := by
  constructor
  · apply ge_of_tendsto (h.tendsto_canonicalRate he hp hc hm hC hN tendsto_const_nhds hw hu)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_nonneg hn.le (stripGap_nonneg (h.bddAbove he) (mul_pos hn hw))
  · rw [h.canonicalRate_eq he hp hc hm hC hN hw hu le_rfl]
    exact csSup_le (scoreSet_nonempty _ _ _) fun _ hq =>
      h.score_bound he hp hm hN hw hu le_rfl hq

/-- The two-variable rate is recovered along any sufficiently long
subquadratic family of finite windows. No continuum nesting property
or length limit is part of the hypotheses. -/
theorem canonical_diagonal (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) {α : Type*} {l : Filter α} {D L : α → ℝ}
    (hD : Tendsto D l atTop) (hL : Tendsto L l atTop)
    (hs : Tendsto (fun x => D x / (L x)^2) l (𝓝 0)) :
    Tendsto (fun x => J (D x) (L x) w / L x) l (𝓝 (canonicalRate J w)) := by
  apply tendsto_order.mpr
  constructor
  · intro ζ hζ
    obtain ⟨D₀, _, hlow⟩ := h.eventually_rectangle_lower he hp hc hm hC hN hw hu hζ
    filter_upwards [hL.eventually hlow, hD.eventually (eventually_ge_atTop D₀)] with x hl hd
    exact hl _ hd
  · exact fun _ ha => (h.canonical_envelope he hp hc hm hC hN hu).diagonal_upper hw hD hL hs ha

/-- An intrinsic description of the canonical reading using only squares. -/
theorem canonical_square (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) :
    Tendsto (fun L : ℝ => J L L w / L) atTop (𝓝 (canonicalRate J w)) := by
  refine h.canonical_diagonal he hp hc hm hC hN hw hu tendsto_id tendsto_id ?_
  refine (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  field_simp

end StripEntropy

end UniqueCFT.Entropy.Sweep
end
