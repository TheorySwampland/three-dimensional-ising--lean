module

public import UniqueCFT.Entropy.Strip.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trimming the ends of the central band

Trimming creates a buffer on all four sides. Its entropy cost is bounded
independently of length. This justifies taking the length limit before
sending the depth to infinity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b D L w C d : ℝ}

/-- The middle band with both ends shortened by D. -/
def innerBand (D w L : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ z.im < w ∧ D < z.re ∧ z.re < L - D}

theorem innerBand_subset (hD : 0 ≤ D) (w L : ℝ) : innerBand D w L ⊆ band 0 w L := by
  rintro z ⟨h₀, hw, hx, hy⟩
  exact ⟨h₀, hw, hD.trans_lt hx, by linarith⟩

theorem window_innerBand (hD : 0 ≤ D) (w L : ℝ) : Window (innerBand D w L) :=
  ⟨((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))).measurableSet,
    (window_band 0 w L).bounded.subset (innerBand_subset hD w L)⟩

theorem area_innerBand (hw : 0 ≤ w) (hL : 2*D ≤ L) :
    volume.real (innerBand D w L) = (L - 2*D)*w := by
  have he : innerBand D w L =
      Complex.measurableEquivRealProd ⁻¹' (Ioo D (L-D) ×ˢ Ioo 0 w) := by
    ext z
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [he, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    ← measureReal_def]
  change (volume.prod volume).real (Ioo D (L-D) ×ˢ Ioo 0 w) = _
  rw [measureReal_prod_prod, Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero,
    max_eq_left (show 0 ≤ L-D-D by linarith), max_eq_left hw]
  ring

theorem average_sub_le_of_subset (hb : SiteBound S b) {A B : Set ℂ} (ha : Window A)
    (hc : Window B) (hab : A ⊆ B) :
    average S B - average S A ≤ (volume.real B - volume.real A)*b := by
  have hi := average_abs_sub_le hb hc ha
  rw [sdiff_eq_empty.mpr hab, measureReal_empty, add_zero,
    measureReal_sdiff hab ha.measurable hc.bounded.measure_lt_top.ne] at hi
  exact (le_abs_self _).trans hi

theorem exteriorCost_trim (hb : SiteBound S b) {A B K : Set ℂ}
    (ha : Window A) (hc : Window B) (hk : Window K) (hab : A ⊆ B) (hbk : B ⊆ K) :
    exteriorCost S B K ≤ exteriorCost S A K + 2 * (volume.real B - volume.real A)*b := by
  have hs : K \ B ⊆ K \ A := fun _ h => ⟨h.1, fun hu => h.2 (hab hu)⟩
  have h₁ := average_sub_le_of_subset hb ha hc hab
  have h₂ := average_sub_le_of_subset hb (hk.sdiff hc) (hk.sdiff ha) hs
  rw [measureReal_sdiff (hab.trans hbk) ha.measurable hk.bounded.measure_lt_top.ne,
    measureReal_sdiff hbk hc.measurable hk.bounded.measure_lt_top.ne] at h₂
  unfold exteriorCost
  linarith only [h₁, h₂]

theorem gap_in_band (hD : 0 ≤ D) (w L : ℝ) : band 0 w L ⊆ band (-D) (w+D) L := by
  rintro z ⟨h₁, h₂, h₃⟩
  exact ⟨by linarith, by linarith, h₃⟩

theorem strip_exterior_trim (hb : SiteBound S b) (hD : 0 ≤ D) (hw : 0 ≤ w) (hL : 2*D ≤ L) :
    exteriorCost S (band 0 w L) (band (-D) (w+D) L) ≤
      exteriorCost S (innerBand D w L) (band (-D) (w+D) L) + 4 * D * w * b := by
  have h := exteriorCost_trim hb (window_innerBand hD w L) (window_band 0 w L)
    (window_band (-D) (w+D) L) (innerBand_subset hD w L) (gap_in_band hD w L)
  rw [area_band hw (by linarith), area_innerBand hw hL] at h
  linarith only [h]

/-- A separated-region estimate is used only for the trimmed band. The
bound allows a constant cost per buffer length in the long direction. -/
def BufferedExterior (S : Finset Site → ℝ) (C d : ℝ) : Prop :=
  ∀ D w L : ℝ, d ≤ D → 0 < w → 2*D ≤ L → w ≤ L →
    exteriorCost S (innerBand D w L) (band (-D) (w+D) L) ≤ C * (1 + L / D)

/-- An upper estimate for the long strip, expressed directly as a
finite-length inequality. -/
theorem BufferedExterior.eventually_le (h : BufferedExterior S C d) (hb : SiteBound S b)
    (hD : 0 < D) (hd : d ≤ D) (hw : 0 < w) :
    ∀ᶠ l in atTop, exteriorCost S (band 0 w l) (band (-D) (w+D) l) ≤
      C * (1 + l/D) + 4 * D * w * b := by
  filter_upwards [eventually_ge_atTop (2*D), eventually_ge_atTop w] with l hl hl'
  exact (strip_exterior_trim hb hD.le hw.le hl).trans
    (add_le_add_left (h D w l hd hw hl hl') _)

end UniqueCFT.Entropy.Sweep
end
