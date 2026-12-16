module

public import UniqueCFT.Entropy.Strip.Lower.Pair

/-! Two adjacent pieces with a gap. The new piece is translated into
a right-aligned buffered rectangle. Its cost depends on its own length
and depth and on the gap, uniformly in the length of the other piece. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d D L W w g : ℝ}

private def panelAt (a c x l : ℝ) : Set ℂ :=
  {z | a < z.im ∧ z.im < c ∧ x < z.re ∧ z.re < x + l}

private theorem window_panelAt (a c x l : ℝ) : Window (panelAt a c x l) := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))).measurableSet,
    (window_strip (max (-a) c) x (x+l)).bounded.subset ?_⟩
  rintro z ⟨ha, hc, hr⟩
  exact ⟨abs_lt.mpr ⟨by linarith [le_max_left (-a) c], hc.trans_le (le_max_right _ _)⟩, hr⟩

private theorem panel_pair (hs : TranslationInvariant S) (D L w u : ℝ) :
    mutualCost S (panelAt (-D) 0 u L) (panelAt w (w+D) u L) = stripMI S D L w := by
  refine mutual_translate hs (window_panelAt _ _ _ _) (window_panelAt _ _ _ _)
    (window_band _ _ _) (window_band _ _ _) ⟨-u, 0⟩ ?_ ?_ <;>
    intro z <;> simp only [panelAt, mem_ofPred_eq, mem_band, Complex.add_re,
      Complex.add_im, zero_add] <;>
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₁, h₂, by linarith, by linarith⟩

private theorem panel_prefix (hs : TranslationInvariant S) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (a c : ℝ) (hdim : c - a = D)
    (hD : 0 < D) (hg : 0 < g) (hd : d ≤ g) (L : ℝ) :
    mutualCost S (band a c W) (panelAt a c (W+g) L) ≤
      C * (3 + max D W / g) := by
  let m := max D W
  have hm : D ≤ m := le_max_left _ _
  have hw : W ≤ m := le_max_right _ _
  have ht : mutualCost S (band a c W) (panelAt a c (W+g) L) =
      mutualCost S (panelAt 0 D (g+m-W) W) (panelAt 0 D (m+2*g) L) := by
    refine mutual_translate hs (window_band _ _ _) (window_panelAt _ _ _ _)
      (window_panelAt _ _ _ _) (window_panelAt _ _ _ _) ⟨g+m-W, -a⟩ ?_ ?_ <;>
      intro z <;> simp only [panelAt, mem_ofPred_eq, mem_band, Complex.add_re, Complex.add_im] <;>
      constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨by linarith, by linarith,
        by linarith, by linarith⟩
  rw [ht]
  refine (mutualCost_le_exteriorCost he (window_panelAt _ _ _ _) (window_panelAt _ _ _ _)
    (window_innerBand hg.le D (m+2*g)) (window_band (-g) (D+g) (m+2*g))
    ?_ ?_ ?_).trans ?_
  · rintro z ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,h₂, by linarith, by linarith⟩
  · exact (innerBand_subset hg.le D _).trans (gap_in_band hg.le _ _)
  · refine Set.disjoint_left.mpr ?_
    rintro z ⟨_,_,h₁,_⟩ ⟨_,_,_,h₂⟩
    exact (lt_asymm h₁ h₂)
  · refine (hp g D (m+2*g) hd hD (by linarith) (by linarith)).trans_eq ?_
    change C * (1 + (m + 2*g) / g) = C * (3 + m / g)
    rw [add_div, mul_div_cancel_right₀ _ hg.ne']
    ring

private theorem join_inclusion (a c : ℝ) (hW : 0 < W) (hg : 0 < g) (hL : 0 ≤ L) :
    band a c W ∪ panelAt a c (W+g) L ⊆ band a c (L + (W+g)) := by
  rintro z (⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩) <;> exact ⟨h₁,h₂,by linarith,by linarith⟩

/-- Joining a new block costs at most one buffered exterior term per
side. The bound also works for a block much deeper than it is long. -/
theorem StripEntropy.join_lower (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 ≤ w)
    (hW : 0 < W) (hg : 0 < g) (hd : d ≤ g) (hL : 0 ≤ L) :
    stripMI S D L w + (stripMI S D W w - 2 * C * (3 + max D W / g)) ≤
      stripMI S D (L + (W+g)) w := by
  have hm := h.mutual_mono
    ((window_band _ _ _).union (window_panelAt _ _ _ _))
    ((window_band _ _ _).union (window_panelAt _ _ _ _))
    (window_band _ _ _) (window_band _ _ _)
    (join_inclusion (-D) 0 hW hg hL) (join_inclusion w (w+D) hW hg hL) (strip_disjoint hw)
  refine le_trans ?_ ((h.mutual_join_le (window_band _ _ _) (window_band _ _ _)
    (window_panelAt _ _ _ _) (window_panelAt _ _ _ _)).trans hm)
  rw [panel_pair h.translate]
  change _ ≤ stripMI S D W w + stripMI S D L w - _ - _
  have hu := panel_prefix h.translate he (W := W) hp (-D) 0 (by ring : 0 - -D = D) hD hg hd L
  have hv := panel_prefix h.translate he (W := W) hp w (w+D) (by ring : w+D-w = D) hD hg hd L
  linarith only [hu, hv]

end UniqueCFT.Entropy.Sweep
end
