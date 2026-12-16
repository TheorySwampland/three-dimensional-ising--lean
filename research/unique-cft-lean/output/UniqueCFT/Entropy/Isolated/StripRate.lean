module

public import UniqueCFT.Entropy.Isolated.StripBand
public import UniqueCFT.Entropy.Isolated.LatticeDelete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two finite edges contribute a bounded amount before division
by the number of periods. The four remaining open rectangles have
the ordinary strip rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Sweep Filter MeasureTheory Set
open scoped Topology

variable {S : Finset Site → ℝ} {b L D e w H R : ℝ}

theorem eraseCost_band (hs : TranslationInvariant S) (he : 0 ≤ e) (w L : ℝ) :
    eraseCost S (band w 0 L) (shallowBand e 0 L) =
      stripCost S w L - stripCost S (w-e) L := by
  rw [eraseCost,average_band_zero hs,band_sdiff_shallow he,average_band hs]

theorem eraseCost_abs_sub (hs : SiteBound S b) {A B X : Set ℂ}
    (ha : Window A) (hb : Window B) (hx : Window X) (hi : A ⊆ B) (hj : X ⊆ A) :
    |eraseCost S B X - eraseCost S A X| ≤ 2 * (volume.real B - volume.real A) * b := by
  have ht {A B : Set ℂ} (ha : Window A) (hb : Window B) (hi : A ⊆ B) :
      |average S B - average S A| ≤ (volume.real B - volume.real A) * b := by
    have he := average_abs_sub_le hs hb ha
    rwa [sdiff_eq_empty.mpr hi,measureReal_empty,add_zero,
      measureReal_sdiff hi ha.measurable hb.bounded.measure_lt_top.ne] at he
  have h₁ := ht ha hb hi
  have h₂ := ht (ha.sdiff hx) (hb.sdiff hx) (sdiff_subset_sdiff hi Subset.rfl)
  rw [measureReal_sdiff (hj.trans hi) hx.measurable hb.bounded.measure_lt_top.ne,
    measureReal_sdiff hj hx.measurable ha.bounded.measure_lt_top.ne,
    sub_sub_sub_cancel_right] at h₂
  rw [eraseCost,eraseCost,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem eraseCost_band_edge (hs : SiteBound S b) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (he : 0 ≤ e) (hw : e < w) :
    |eraseCost S (band w (-D) (L+D)) (shallowBand e 0 L) -
      eraseCost S (band w 0 L) (shallowBand e 0 L)| ≤ 4*D*w*b := by
  apply (eraseCost_abs_sub hs (band_window _ _ _) (band_window _ _ _)
    (shallowBand_window _ _ _) (band_extend hD le_rfl L) (shallowBand_subset hw _ _)).trans
  rw [band_area (he.trans hw.le) (show -D ≤ L+D by linarith),band_area (he.trans hw.le) hL]
  exact le_of_eq (by ring)

theorem period_strip_rate (hs : StripEntropy S b) (hw : 0 ≤ w) (hL : 0 < L) :
    Tendsto (fun n : ℕ => stripCost S w (n*L) / n) atTop (𝓝 (L * stripRate S w)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*L) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hL
  apply (((hs.tendsto_rate hw).comp ht).const_mul L).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  field_simp

theorem eraseCost_band_rate (hs : StripEntropy S b) (hL : 0 < L)
    (he : 0 ≤ e) (hw : e < w) :
    Tendsto (fun n : ℕ => eraseCost S (band w 0 (n*L)) (shallowBand e 0 (n*L)) / n)
      atTop (𝓝 (L * (stripRate S w - stripRate S (w-e)))) := by
  simp_rw [eraseCost_band hs.translate he,sub_div,mul_sub]
  exact (period_strip_rate hs (he.trans hw.le) hL).sub
    (period_strip_rate hs (sub_nonneg.mpr hw.le) hL)

theorem eraseCost_offset_rate (hs : StripEntropy S b) (hL : 0 < L) (hD : 0 ≤ D)
    (he : 0 ≤ e) (hw : e < w) :
    Tendsto (fun n : ℕ => eraseCost S (band w (-D) (n*L+D)) (shallowBand e 0 (n*L)) / n)
      atTop (𝓝 (L * (stripRate S w - stripRate S (w-e)))) := by
  suffices ht : Tendsto (fun n : ℕ =>
      eraseCost S (band w (-D) (n*L+D)) (shallowBand e 0 (n*L)) / n -
        eraseCost S (band w 0 (n*L)) (shallowBand e 0 (n*L)) / n) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using ht.add (eraseCost_band_rate hs hL he hw)
  apply squeeze_zero_norm _ ((tendsto_const_nhds (x := 4*D*w*b)).div_atTop
    tendsto_natCast_atTop_atTop)
  intro n
  simp only [← sub_div,Real.norm_eq_abs,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact eraseCost_band_edge hs.site hD (mul_nonneg (Nat.cast_nonneg _) hL.le) he hw

/-- The cost per period of increasing the depth has a limit bounded
solely by the deficit of the shallower residual strip. -/
theorem eraseCost_strip_rate (hs : StripEntropy S b)
    (hb : BddAbove (stripRate S '' Ioi 0))
    (hL : 0 < L) (hD : 0 ≤ D) (he : 0 ≤ e) (hr : e < 2*R) (hH : 2*R ≤ H) :
    ∃ t ≤ L * stripGap S (2*R-e), Tendsto (fun n : ℕ =>
      (eraseCost S (band (2*R) 0 (n*L)) (shallowBand e 0 (n*L)) -
        eraseCost S (band H (-D) (n*L+D)) (shallowBand e 0 (n*L))) / n)
          atTop (𝓝 t) := by
  have ht := (eraseCost_band_rate hs hL he hr).sub
    (eraseCost_offset_rate hs hL hD he (hr.trans_le hH))
  refine ⟨_,?_,by simpa only [sub_div] using ht⟩
  rw [← mul_sub,stripGap]
  apply mul_le_mul_of_nonneg_left _ hL.le
  have h₁ := stripGap_nonneg hb (he.trans_lt hr)
  have h₂ := hs.monotone (sub_pos.mpr (hr.trans_le hH)) (he.trans_lt (hr.trans_le hH))
    (sub_le_self H he)
  unfold stripGap at h₁
  linarith only [h₁,h₂]

end UniqueCFT.Entropy.Isolated
end
