module

public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Open finite bands for the lattice deletion argument. Put the
horizontal seam into the erased shallow band. The remainder is then
exactly an open translated rectangle, at every sampling frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Sweep Filter MeasureTheory Set
open scoped Topology

def band (w a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ 0 < z.im ∧ z.im < w}

def shallowBand (e a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ 0 < z.im ∧ z.im ≤ e}

variable {S : Finset Site → ℝ} {a b w e D H L : ℝ}

theorem band_window (w a b : ℝ) : Window (band w a b) := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))).measurableSet,
    (window_strip w a b).bounded.subset ?_⟩
  rintro z ⟨ha,hb,h₀,hw⟩
  exact ⟨by rwa [abs_of_pos h₀],ha,hb⟩

theorem shallowBand_subset (hew : e < w) (a b : ℝ) : shallowBand e a b ⊆ band w a b :=
  fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans_lt hew⟩

theorem shallowBand_window (e a b : ℝ) : Window (shallowBand e a b) := by
  exact ⟨((isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
        (isClosed_le Complex.continuous_im continuous_const).measurableSet))),
    (band_window (e+1) a b).bounded.subset
      (shallowBand_subset (lt_add_one e) _ _)⟩

theorem band_extend (hD : 0 ≤ D) (hw : w ≤ H) (L : ℝ) :
    band w 0 L ⊆ band H (-D) (L+D) := by
  rintro z ⟨hx,hy,h₀,h⟩
  exact ⟨(neg_nonpos.mpr hD).trans_lt hx,hy.trans_le (le_add_of_nonneg_right hD),h₀,h.trans_le hw⟩

theorem band_area (hw : 0 ≤ w) (hab : a ≤ b) : volume.real (band w a b) = (b-a)*w := by
  have he : band w a b = Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo 0 w) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he,measureReal_def,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    ← measureReal_def]
  change (volume.prod volume).real (Ioo a b ×ˢ Ioo 0 w) = _
  rw [measureReal_prod_prod,Real.volume_real_Ioo,Real.volume_real_Ioo,sub_zero,
    max_eq_left (sub_nonneg.mpr hab),max_eq_left hw]

theorem band_sdiff_shallow (he : 0 ≤ e) (w L : ℝ) :
    band w 0 L \ shallowBand e 0 L = Sweep.band e w L := by
  ext z
  constructor
  · rintro ⟨⟨hx,hy,h₀,h⟩,hn⟩
    exact ⟨lt_of_not_ge fun hz => hn ⟨hx,hy,h₀,hz⟩,h,hx,hy⟩
  · rintro ⟨he',hw,hx,hy⟩
    exact ⟨⟨hx,hy,he.trans_lt he',hw⟩,fun hz => he'.not_ge hz.2.2.2⟩

theorem average_band_zero (hs : TranslationInvariant S) (w L : ℝ) :
    average S (band w 0 L) = stripCost S w L := by
  have he : band w 0 L = Sweep.band 0 w L := by
    ext z
    exact ⟨fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩⟩
  rw [he,average_band hs,sub_zero]

end UniqueCFT.Entropy.Isolated
end
