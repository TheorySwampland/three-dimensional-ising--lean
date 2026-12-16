module

public import UniqueCFT.Entropy.Strip.Lower.Recovery

/-! Repeating the recovered block inside an arbitrary sufficiently
deep and long continuum rectangle. The discrete repetitions are all
performed at one common lattice scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d w ζ η δ D W L g E : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ}

theorem FixedRectangles.at_margin (h : FixedRectangles S J N)
    (hw : 0 < w) (hδ : 0 < δ) (hD : 2*δ < D) (hL : 2*δ < L) (hy : J D L w < η) :
    ∀ᶠ n in atTop, stripMI S (N n * (D-2*δ)) (N n * (L-2*δ)) (N n * (w+2*δ)) < η := by
  let u := w+2*δ
  have hu : 0 < u := by unfold u; positivity
  have hh := h.upper u hu ((D-2*δ)/u) ((L-2*δ)/u) 1 δ
    (div_pos (sub_pos.mpr hD) hu) (div_pos (sub_pos.mpr hL) hu)
    zero_lt_one hδ (by rw [one_mul]; unfold u; linarith) η (by
      rw [div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hu.ne', one_mul,
        sub_add_cancel, sub_add_cancel, show u-2*δ = w by unfold u; ring]
      exact hy)
  filter_upwards [hh] with n hn
  rwa [mul_left_comm ((D-2*δ)/u), mul_left_comm ((L-2*δ)/u),
    div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hu.ne', one_mul] at hn

/-- A finite lattice repetition forces the corresponding continuum
lower bound whenever the target rectangle contains the row with margin. -/
theorem StripEntropy.repeated_block_le (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hm : ExteriorMonotone S) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) (hδ : 0 < δ) (hD : 0 < D) (hW : 0 < W) (hg : 0 < g)
    (hblock : ∀ᶠ n in atTop, η * (W+g) + 2*C*(3+max D W/g) <
      stripMI S (N n*D) (N n*W) (N n*(w+2*δ)))
    {k : ℕ} (hk : 0 < k) (hE : D+2*δ ≤ E) (hL : (k : ℝ)*(W+g) ≤ L-2*δ) :
    (k : ℝ)*(η*(W+g)) ≤ J E L w := by
  have hE' : 2*δ < E := by linarith
  have hL' : 2*δ < L := by
    have ht : 0 < (k : ℝ)*(W+g) := by positivity
    linarith
  by_contra! hv
  obtain ⟨n, hn, hd, hb, hupp⟩ := ((hN.eventually (eventually_gt_atTop 0)).and
    (((hN.atTop_mul_const hg).eventually (eventually_ge_atTop d)).and
      (hblock.and (hu.at_margin hw hδ hE' hL' hv)))).exists
  have hs := h.blocks_lower hm he (mul_pos hn hD) (mul_pos hn (by positivity :
    0 < w+2*δ)).le (mul_pos hn hW) (mul_pos hn hg) hd k
  have hmax : max (N n*D) (N n*W) = N n * max D W := by
    rcases le_total D W with hl | hl
    · rw [max_eq_right hl, max_eq_right (mul_le_mul_of_nonneg_left hl hn.le)]
    · rw [max_eq_left hl, max_eq_left (mul_le_mul_of_nonneg_left hl hn.le)]
  rw [hmax, mul_div_mul_left _ _ hn.ne', ← mul_add, mul_left_comm (k : ℝ)] at hs
  have hmono := h.stripMI_mono (mul_le_mul_of_nonneg_left
    (show D ≤ E - 2*δ by linarith) hn.le) (mul_le_mul_of_nonneg_left hL hn.le)
    (mul_pos hn (by positivity : 0 < w + 2*δ)).le
  exact hupp.not_ge ((mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hb.le)
    (Nat.cast_nonneg k)).trans (hs.trans hmono))

/-- A single bounded-depth threshold works for every sufficiently
long window and every larger depth. No monotonicity of the continuum
window data is assumed. -/
theorem StripEntropy.eventually_rectangle_lower (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) (hζ : ζ < canonicalRate J w) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ D ≥ D₀, ζ < J D L w / L := by
  obtain ⟨η, hη, hη'⟩ := exists_between hζ
  obtain ⟨δ, D, W, g, hδ, hD, hW, hg, hblock⟩ :=
    h.exists_recovery_block he hp hc hm hC hN hw hu hη'
  refine ⟨D+2*δ, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_fill (add_pos hW hg) hη (by positivity : 0 < 2*δ)] with L hl hfill
  intro E hE
  obtain ⟨k, hk, hL, hlt⟩ := hfill
  exact (lt_div_iff₀ hl).mpr (hlt.trans_le
    (h.repeated_block_le he hm hN hw hu hδ hD hW hg hblock hk hE hL))

theorem StripEntropy.canonical_approximation (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hu : FixedRectangles S J N) :
    RectangleApproximation J (canonicalRate J) := by
  intro z hz ζ hζ
  obtain ⟨D₀, hD, hL⟩ := h.eventually_rectangle_lower he hp hc hm hC hN hz hu hζ
  exact ⟨D₀, hD, (hL.mono fun _ ht => ht D₀ le_rfl).frequently⟩

end UniqueCFT.Entropy.Sweep
end
