module

public import UniqueCFT.Entropy.Strip.Transfer
public import UniqueCFT.Entropy.Strip.Lower.Stability
public import UniqueCFT.Entropy.Strip.Lower.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-window transfer without prior continuum continuity

To transfer at width w, use the lower comparison on a slightly narrower
lattice strip and the upper comparison on a slightly wider one. Choose
the margins so that the limiting rectangles have width exactly w in
both comparisons. Concavity on the lattice controls both changes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter Set
open scoped Topology

variable {S : Finset Site → ℝ} {b C d A w η θ ξ : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {N r : ℕ → ℝ}

/-- Comparisons of bounded rectangles at *fixed* real widths. -/
structure FixedRectangles (S : Finset Site → ℝ) (J : ℝ → ℝ → ℝ → ℝ) (N : ℕ → ℝ) : Prop where
  upper : ∀ u : ℝ, 0 < u → RectangleUpper S J N (fun _ => u) u
  lower : ∀ u : ℝ, 0 < u → RectangleLower S J N (fun _ => u) u

theorem StripEntropy.upper_of_margin (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hj : RectangleEnvelope J i A) (hu : FixedRectangles S J N)
    (ht : 0 < θ) (ht' : 8*θ ≤ 1) (hx : 0 < ξ) (hz : 0 < (1-2*θ)*w-2*ξ)
    (hη : i ((1-2*θ)*w-2*ξ) < η) :
    ∀ᶠ n in atTop, N n * stripGap S (N n*w) < η := by
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hη
  have herr : Tendsto (fun m : ℝ => 50*C/(m*θ*w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_mul_const
      ht).atTop_mul_const hw)
  obtain ⟨m, hm, hj', he'⟩ :=
    ((eventually_ge_atTop (8:ℝ)).and ((eventually_diagonal_upper hj hw hz hu₁).and
      (herr.eventually_lt_const (sub_pos.mpr hu₂)))).exists
  exact h.upper_of_rectangle he hp hc hC hN tendsto_const_nhds hw (hu.upper w hw) ht ht' hx hz hm
    (by linarith only [hj', he'])

theorem small_offset {ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ < w ∧ K*(4*δ) < ε ∧ K*(2*δ) < ε := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have he (a : ℝ) : Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using ht.const_mul a
  have hs (a : ℝ) : Tendsto (fun x : ℝ => K*(a*x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (he a).const_mul K
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (((he 8).eventually_lt_const hw).and
    (((hs 4).eventually_lt_const hε).and ((hs 2).eventually_lt_const hε)))).exists

theorem StripEntropy.tendsto_width (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hj : RectangleEnvelope J i A) (ha : RectangleApproximation J i)
    (hu : FixedRectangles S J N) :
    Tendsto (fun n => N n * stripGap S (N n*w)) atTop (𝓝 (i w)) := by
  let K := 4*C/(w/2)^2
  have ht := (hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨v, hv, hv'⟩ := exists_between hx
    obtain ⟨δ, hδ, hd, _, hl⟩ := small_offset hw (sub_pos.mpr hv) K
    have hz : 0 < w - 2*δ := by linarith
    have hlo := h.lower_of_rectangle hm he hN tendsto_const_nhds hz ha
      (hu.lower _ hz) hδ (show v < i (w-2*δ+2*δ) by rwa [sub_add_cancel])
    filter_upwards [ht, hlo, hN.eventually (eventually_gt_atTop 0)] with n hn hr hn'
    have hc' := h.width_stability he hp hn' (half_pos hw) hn
      (show w/2 ≤ w-2*δ by linarith) (half_le_self hw.le)
    rw [show w-2*δ-w = -(2*δ) by ring, abs_neg, abs_of_pos (by positivity : 0 < 2*δ)] at hc'
    exact lt_of_lt_of_le (show x < v - K*(2*δ) by linarith)
      (by dsimp only [K]; linarith only [(abs_le.mp hc').2, hr])
  · intro y hy
    obtain ⟨v, hv, hv'⟩ := exists_between hy
    obtain ⟨δ, hδ, hd, hl, _⟩ := small_offset hw (sub_pos.mpr hv') K
    let z := w + 4*δ
    have hz : 0 < z := by unfold z; positivity
    have hθ : 8*(δ/z) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hz, one_mul]
      unfold z
      linarith
    have hz' : (1-2*(δ/z))*z-2*δ = w := by
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']
      unfold z
      ring
    have hup := h.upper_of_margin he hp hc hC hN hz hj hu (div_pos hδ hz) hθ hδ
      (by rwa [hz']) (show i ((1-2*(δ/z))*z-2*δ) < v by rwa [hz'])
    filter_upwards [ht, hup, hN.eventually (eventually_gt_atTop 0)] with n hn hr hn'
    have hc' := h.width_stability he hp hn' (half_pos hw) hn
      (half_le_self hw.le) (show w/2 ≤ z by unfold z; linarith)
    rw [show w-z = -(4*δ) by unfold z; ring, abs_neg, abs_of_pos (by positivity : 0 < 4*δ)] at hc'
    exact lt_of_le_of_lt (show N n * stripGap S (N n*w) ≤ v + K*(4*δ) by
      dsimp only [K]; linarith only [(abs_le.mp hc').2, hr]) (by linarith)

theorem StripEntropy.tendsto_moving_width (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w)
    (hj : RectangleLaw J A) (hu : FixedRectangles S J N) :
    Tendsto (fun n => N n * stripGap S (N n*r n)) atTop (𝓝 (rectangleRate J w)) := by
  have hw' := half_pos hw
  have ht := h.tendsto_width he hp hc hm hC hN hw hj.bounds.2 hj.bounds.1 hu
  apply ht.congr_dist
  have hv := (hr.const_sub w).abs.const_mul (4*C/(w/2)^2)
  rw [sub_self, abs_zero, mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const (half_pos hw')).eventually (eventually_ge_atTop d),
    hr.eventually_const_lt (half_lt_self hw)] with n hn hd hn'
  rw [Real.dist_eq]
  exact h.width_stability he hp hn hw' hd (half_le_self hw.le) hn'.le

end UniqueCFT.Entropy.Sweep
end
