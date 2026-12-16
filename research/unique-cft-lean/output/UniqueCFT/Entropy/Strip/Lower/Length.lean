module

public import UniqueCFT.Entropy.Strip.Lower.Row
public import UniqueCFT.Entropy.Strip.Upper

/-! The finite-depth lattice rate from averaged mutual information.
The strip deficit is the large-depth limit, with an explicit error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d D w : ℝ}

/-- A finite-depth row of pairs at fixed spacing. -/
def stripPairRate (S : Finset Site → ℝ) (D w : ℝ) : ℝ :=
  limUnder atTop (fun L : ℝ => stripMI S D L w / L)

theorem StripEntropy.pair_row (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 ≤ w) :
    RowLaw (fun L => stripMI S D L w) D C d where
  nonneg L _ := h.stripMI_nonneg D L w
  mono := fun _ _ _ _ hl => h.stripMI_mono le_rfl hl hw
  repeat_le _ _ hW hg hd n := h.blocks_lower he hp hD hw hW hg hd n
  linear := by
    refine ⟨2 * D * b, 0, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    have hu := average_le_area h.site h.empty (window_band (-D) 0 L)
    have hv := average_le_area h.site h.empty (window_band w (w+D) L)
    rw [area_band (neg_nonpos.mpr hD.le) hL] at hu
    rw [area_band (le_add_of_nonneg_right hD.le) hL] at hv
    unfold stripMI
    linarith only [hu, hv, average_nonneg h.nonneg (band (-D) 0 L ∪ band w (w+D) L)]

theorem StripEntropy.tendsto_stripPairRate (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 ≤ w) :
    Tendsto (fun L : ℝ => stripMI S D L w / L) atTop (𝓝 (stripPairRate S D w)) :=
  (h.pair_row he hp hD hw).tendsto

theorem StripEntropy.depthRate_le_pair (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 ≤ w) :
    depthRate S D w ≤ stripPairRate S D w := by
  apply le_of_tendsto_of_tendsto (h.tendsto_base hD.le hw) (h.tendsto_stripPairRate he hp hD hw)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  exact div_le_div_of_nonneg_right (h.base_le hD.le hw hL) hL

theorem StripEntropy.pair_le_gap (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 < w) :
    stripPairRate S D w ≤ stripGap S w := by
  have hr := h.pair_row he hp hD hw.le
  rw [stripPairRate, hr.tendsto_sup.limUnder_eq]
  refine csSup_le ⟨_, 1, max 1 d, zero_lt_one, zero_lt_one.trans_le (le_max_left _ _),
    le_max_right _ _, rfl⟩ ?_
  rintro _ ⟨W, g, hW, hg, hd, rfl⟩
  exact h.stripGap_lower he hp hD hw hW hg hd

/-- At fixed width, the finite-depth rate converges to the strip deficit. -/
theorem StripEntropy.tendsto_pair_depth (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hw : 0 < w) :
    Tendsto (fun D : ℝ => stripPairRate S D w) atTop (𝓝 (stripGap S w)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.tendsto_depthRate hp w)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact h.depthRate_le_pair he hp hD hw.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    exact h.pair_le_gap he hp hD hw

/-- The exterior error is at most twice the separated-rectangle
constant divided by the depth. -/
theorem StripEntropy.pair_error (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hs : SeparatedStrips S C d)
    (hD : 0 < D) (hd : d ≤ D) (hw : 0 < w) :
    |stripGap S w - stripPairRate S D w| ≤ 2 * (C / D) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h.pair_le_gap he hp hD hw))]
  linarith only [h.gap_le_depth hp hs hw hD hd, h.depthRate_le_pair he hp hD hw.le]

end UniqueCFT.Entropy.Sweep
end
