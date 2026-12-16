module

public import UniqueCFT.Entropy.Strip.Lower.Score
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A strip reading defined from bounded continuum windows alone.
The penalty parameter in the block scores becomes immaterial above
the lattice comparison constant. No continuum rate law is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

/-- The supremal finite score stabilizes as the end penalty grows.
This definition uses the bounded window data only. -/
def canonicalRate (J : ℝ → ℝ → ℝ → ℝ) (w : ℝ) : ℝ :=
  limUnder atTop (fun A : ℝ => scoreRate J A w)

variable {S : Finset Site → ℝ} {b C d A w : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {N r : ℕ → ℝ}

namespace StripEntropy

theorem tendsto_scoreRate (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) (hA : C ≤ A) :
    Tendsto (fun n => N n * stripGap S (N n*w)) atTop (𝓝 (scoreRate J A w)) := by
  refine tendsto_order.mpr ⟨fun _ hζ => h.eventually_above_rate he hp hm hN hw hu hA hζ, ?_⟩
  intro η hη
  obtain ⟨v, hv, hv'⟩ := exists_between hη
  obtain ⟨δ, hδ, hd, hl, _⟩ := small_offset hw (sub_pos.mpr hv') (4*C/(w/2)^2)
  let z := w + 4*δ
  have hz : 0 < z := by unfold z; positivity
  have hθ : 8*(δ/z) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hz, one_mul]
    unfold z
    linarith only [hw, hd]
  have hz' : (1-2*(δ/z))*z-2*δ = w := by
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']
    unfold z
    ring
  have henv := h.score_envelope he hp hm hN hu hA
  have hup := h.upper_of_margin he hp hc hC hN hz henv hu (div_pos hδ hz) hθ hδ
    (by rwa [hz']) (show scoreRate J A ((1-2*(δ/z))*z-2*δ) < v by rwa [hz'])
  filter_upwards [hup, hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d)]
    with n hr hn hn'
  have hst := h.width_stability he hp hn (half_pos hw) hn'
    (half_le_self hw.le) (show w/2 ≤ z by unfold z; linarith only [hw, hδ])
  rw [show w-z = -(4*δ) by unfold z; ring, abs_neg, abs_of_pos (by positivity : 0 < 4*δ)] at hst
  linarith only [(abs_le.mp hst).2, hr, hl]

/-- Any sufficiently large comparison penalty gives the same answer.
The limiting window reading therefore has no lattice-dependent parameter. -/
theorem canonicalRate_eq (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) (hA : C ≤ A) :
    canonicalRate J w = scoreRate J A w := by
  unfold canonicalRate
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop C] with B hB
  exact tendsto_nhds_unique (h.tendsto_scoreRate he hp hc hm hC hN hw hu hA)
    (h.tendsto_scoreRate he hp hc hm hC hN hw hu hB)

/-- Transfer from fixed bounded rectangles along any positive limiting
width. The actual lattice widths may vary with the mesh. -/
theorem tendsto_canonicalRate (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) (hu : FixedRectangles S J N) :
    Tendsto (fun n => N n * stripGap S (N n*r n)) atTop (𝓝 (canonicalRate J w)) := by
  rw [h.canonicalRate_eq he hp hc hm hC hN hw hu le_rfl]
  apply (h.tendsto_scoreRate he hp hc hm hC hN hw hu le_rfl).congr_dist
  have ht := (hr.const_sub w).abs.const_mul (4*C/(w/2)^2)
  rw [sub_self, abs_zero, mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d),
    hr.eventually_const_lt (half_lt_self hw)] with n hn hd hx
  rw [Real.dist_eq]
  exact h.width_stability he hp hn (half_pos hw) hd (half_le_self hw.le) hx.le

/-- If the continuum rectangles already obey a geometric law, the
bounded-window reading agrees with the iterated strip limit. -/
theorem canonicalRate_eq_rectangleRate (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hj : RectangleLaw J A) (hu : FixedRectangles S J N) :
    canonicalRate J w = rectangleRate J w :=
  tendsto_nhds_unique (h.tendsto_canonicalRate he hp hc hm hC hN tendsto_const_nhds hw hu)
    (h.tendsto_moving_width he hp hc hm hC hN tendsto_const_nhds hw hj hu)

end StripEntropy

end UniqueCFT.Entropy.Sweep
end
