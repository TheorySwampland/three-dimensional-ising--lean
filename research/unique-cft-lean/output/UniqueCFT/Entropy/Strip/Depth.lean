module

public import UniqueCFT.Entropy.Strip.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-depth strip

Two parallel rectangles are separated by a gap of width w. Closing
the two horizontal seams changes no averaged entropy. The exterior
term in the resulting identity uses only entropies of bounded regions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory
variable {S : Finset Site → ℝ} {b D L w : ℝ}

/-- Averaged mutual information of two rectangles of depth D,
length L and separation w, for an entropy vanishing on the empty set. -/
def stripMI (S : Finset Site → ℝ) (D L w : ℝ) : ℝ :=
  average S (band (-D) 0 L) + average S (band w (w+D) L) -
    average S (band (-D) 0 L ∪ band w (w+D) L)

/-- Exterior information expressed via the three finite-region entropies. -/
def exteriorCost (S : Finset Site → ℝ) (A K : Set ℂ) : ℝ :=
  average S A + average S K - average S (K \ A)

theorem area_band {a d : ℝ} (had : a ≤ d) (hL : 0 ≤ L) :
    volume.real (band a d L) = L * (d-a) := by
  have he : band a d L = Complex.measurableEquivRealProd ⁻¹' (Ioo 0 L ×ˢ Ioo a d) := by
    ext z
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [he, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    ← measureReal_def]
  change (volume.prod volume).real (Ioo 0 L ×ˢ Ioo a d) = _
  rw [measureReal_prod_prod, Real.volume_real_Ioo, Real.volume_real_Ioo,
    sub_zero, max_eq_left hL, max_eq_left (sub_nonneg.mpr had)]

theorem average_eq_of_inclusion_area (hb : SiteBound S b) {A B : Set ℂ}
    (ha : Window A) (hc : Window B) (hab : A ⊆ B)
    (hv : volume.real A = volume.real B) : average S A = average S B := by
  have ht := average_abs_sub_le hb ha hc
  rw [sdiff_eq_empty.mpr hab, measureReal_empty, measureReal_sdiff hab ha.measurable
    hc.bounded.measure_lt_top.ne, hv, sub_self, add_zero, zero_mul] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

/-- The union of the two bands and the complement of the central gap
in the full rectangle agree up to the two seams of zero area. -/
theorem average_pair_bands (hb : SiteBound S b) (hD : 0 ≤ D) (hw : 0 ≤ w) (hL : 0 ≤ L) :
    average S (band (-D) 0 L ∪ band w (w+D) L) =
    average S (band (-D) (w+D) L \ band 0 w L) := by
  have hc := window_band (-D) (w+D) L
  have hg := window_band 0 w L
  have ha := window_band (-D) 0 L
  have ht := window_band w (w+D) L
  have hsub : band 0 w L ⊆ band (-D) (w+D) L := by
    rintro z ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, h₃⟩
  have he : Disjoint (band (-D) 0 L) (band w (w+D) L) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h₁, _⟩ ⟨h₂, _⟩
    linarith
  apply average_eq_of_inclusion_area hb (ha.union ht) (hc.sdiff hg)
  · rintro z (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact ⟨⟨h₁, by linarith, h₃⟩, fun hz => (lt_asymm h₂ hz.1)⟩
    · exact ⟨⟨by linarith, h₂, h₃⟩, fun hz => (lt_asymm h₁ hz.2.1)⟩
  · rw [measureReal_union he ht.measurable ha.bounded.measure_lt_top.ne
        ht.bounded.measure_lt_top.ne,
      measureReal_sdiff hsub hg.measurable hc.bounded.measure_lt_top.ne,
      area_band (neg_nonpos.mpr hD) hL, area_band (le_add_of_nonneg_right hD) hL,
      area_band (show -D ≤ w+D by linarith) hL, area_band hw hL]
    ring

theorem stripMI_decomposition (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hD : 0 ≤ D) (hw : 0 ≤ w) (hL : 0 ≤ L) :
    stripMI S D L w = 2 * stripCost S D L - stripCost S (2*D+w) L -
      stripCost S w L + exteriorCost S (band 0 w L) (band (-D) (w+D) L) := by
  rw [stripMI, average_pair_bands hb hD hw hL, exteriorCost, average_band hs,
    average_band hs, average_band hs, average_band hs, show w+D - -D = 2*D+w by ring,
    zero_sub, neg_neg, add_sub_cancel_left, sub_zero]
  ring

end UniqueCFT.Entropy.Sweep
end
