module

public import UniqueCFT.Entropy.Strip.Rate

/-! A uniform bound on moving the gap width. Only the concavity of
the lattice strip entropy and its inverse-width deficit bound enter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d N w x y : ℝ}

private theorem width_slope (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hN : 0 < N) (hw : 0 < w)
    (hd : d ≤ N * (w/2)) (hx : w ≤ x) (hxy : x < y) :
    slope (stripRate S) (N*x) (N*y) ≤ (C / (N*(w/2))) / (N*(w/2)) := by
  let a := N * (w/2)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hw' : a < N*w := mul_lt_mul_of_pos_left (half_lt_self hw) hN
  have hx' := mul_le_mul_of_nonneg_left hx hN.le
  have hy' := mul_lt_mul_of_pos_left hxy hN
  have hax := hw'.trans_le hx'
  have hay := hax.trans hy'
  have hc := stripRate_concave h.submod h.translate h.nonneg h.site
  have hs : slope (stripRate S) (N*y) (N*x) ≤ slope (stripRate S) (N*y) a :=
    hc.antitoneOn_slope_lt (ha.trans hay) ⟨ha, hay⟩ ⟨ha.trans hax, hy'⟩ hax.le
  rw [slope_comm _ (N*y) (N*x), slope_comm _ (N*y) a] at hs
  refine hs.trans ((hc.antitoneOn_slope_gt ha ⟨ha.trans hw', hw'⟩
    ⟨ha.trans hay, hay⟩ (hx'.trans hy'.le)).trans ?_)
  rw [slope_def_field, show N*w-a = a by dsimp only [a]; ring]
  refine div_le_div_of_nonneg_right ?_ ha.le
  have hgap := h.gap_le he hp ha hd
  have hpos := stripGap_nonneg (h.bddAbove he) (ha.trans hw')
  unfold stripGap at *
  linarith only [hgap, hpos]

private theorem width_ordered (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hN : 0 < N) (hw : 0 < w)
    (hd : d ≤ N * (w/2)) (hx : w ≤ x) (hxy : x < y) :
    |N * stripGap S (N*x) - N * stripGap S (N*y)| ≤ (4*C / w^2) * |x-y| := by
  have hs := width_slope h he hp hN hw hd hx hxy
  have hu := mul_lt_mul_of_pos_left hxy hN
  have hx' := mul_pos hN (hw.trans_le hx)
  have hp' := h.monotone hx' (hx'.trans hu) hu.le
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hu)] at hs
  have heq : N * stripGap S (N*x) - N * stripGap S (N*y) =
      N * (stripRate S (N*y) - stripRate S (N*x)) := by unfold stripGap; ring
  rw [heq, abs_of_nonneg (mul_nonneg hN.le (sub_nonneg.mpr hp')), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy.le)]
  refine (mul_le_mul_of_nonneg_left hs hN.le).trans_eq ?_
  field_simp
  ring

/-- Uniform local Lipschitz continuity in physical gap width. The
constant is independent of the lattice scale once the half-width is
above the microscopic threshold. -/
theorem StripEntropy.width_stability (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hN : 0 < N) (hw : 0 < w)
    (hd : d ≤ N * (w/2)) (hx : w ≤ x) (hy : w ≤ y) :
    |N * stripGap S (N*x) - N * stripGap S (N*y)| ≤ (4*C / w^2) * |x-y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact width_ordered h he hp hN hw hd hx hxy
  · simp
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact width_ordered h he hp hN hw hd hy hyx

end UniqueCFT.Entropy.Sweep
end
