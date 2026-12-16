module

public import UniqueCFT.Entropy.Roll.Remote
import Mathlib.Analysis.Real.Pi.Bounds

/-! Restricting the area integral to a single fixed central sector.
Rotation averaging then yields a weighted integral over radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r t η δ y c ρ φ l : ℝ}

def sector (δ : ℝ) := Ioo (π/2-δ) (π/2+δ)

theorem sector_subset (hd : 16*δ ≤ 1) : sector δ ⊆ Ioo (-π) π :=
  Ioo_subset_Ioo (by linarith [pi_gt_three]) (by linarith [pi_gt_three])

theorem sector_in (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hr : ρ ∈ Ico s r) (hφ : φ ∈ sector δ) :
    capPoint ρ 0 φ ∈ focus s r t η δ := by
  have hp := h.inner.trans_le hr.1
  have hx : |π/2-φ| ≤ δ := abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have he := turn_dist (capPoint ρ 0 (π/2)) (π/2-φ)
  rw [turn_cap, Far.capPoint_norm hp, capPoint_re, capPoint_re, sin_pi_div_two,
    zero_add, zero_add, mul_one] at he
  have hu : sin φ ≥ 1-δ := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [(abs_le.mp he).1, mul_le_mul_of_nonneg_right hx hp.le]
  refine ⟨mem_shell.mpr (by rw [Far.capPoint_norm hp]; exact ⟨hr.2,hr.1⟩), ?_, ?_⟩
  · rw [dir, capPoint_re, zero_add, Far.capPoint_norm hp, mul_div_cancel_left₀ _ hp.ne']
    linarith only [hu, hd, le_abs_self t, hδ]
  rw [capPoint_im, abs_mul, abs_of_pos hp, Far.capPoint_norm hp, ← sin_pi_div_two_sub, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans hx) hp.le

theorem inner_polar {f : ℂ → ℝ} (hs : 0 < s) (hr : s ≤ r)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    IntegrableOn (fun ρ => ρ * ∫ φ in Ioo (-π) π, f (capPoint ρ 0 φ)) (Ico s r) := by
  have hi : Integrable (fun p : ℝ × ℝ => p.1 * f (capPoint p.1 0 p.2))
      ((volume.restrict (Ico s r)).prod (volume.restrict (Ioo (-π) π))) := by
    have hm : Measurable (fun p : ℝ × ℝ => p.1 * f (capPoint p.1 0 p.2)) :=
      measurable_fst.mul (hf.comp (measurable_capPoint measurable_fst
        measurable_const measurable_snd))
    apply Integrable.of_bound hm.aestronglyMeasurable (r*M)
    have hh : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ico s r)).prod (volume.restrict (Ioo (-π) π)),
        p.1 ∈ Ico s r := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
    filter_upwards [hh] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hs.trans_le hp.1)]
    exact mul_le_mul hp.2.le (hb _) (abs_nonneg _) (hs.le.trans hr)
  simpa only [IntegrableOn, integral_const_mul] using! hi.integral_prod_left

theorem lower_sector {f : ℂ → ℝ} (hδ : 0 < δ) (hd : 16*δ ≤ 1)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hn : ∀ z, 0 ≤ f z)
    (hl : ∀ φ ∈ sector δ, c ≤ f (capPoint ρ 0 φ)) :
    2*δ*c ≤ ∫ φ in Ioo (-π) π, f (capPoint ρ 0 φ) := by
  have hi : IntegrableOn (fun φ => f (capPoint ρ 0 φ)) (Ioo (-π) π) :=
    Integrable.of_bound (hf.comp (measurable_capPoint measurable_const
      measurable_const measurable_id')).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have : IsFiniteMeasure (volume.restrict (sector δ)) := by unfold sector; infer_instance
  have hu := sector_subset hd
  have hc : (∫ _ in sector δ, c) = 2*δ*c := by
    rw [setIntegral_const, sector, volume_real_Ioo,
      max_eq_left (by linarith : 0 ≤ π/2+δ-(π/2-δ)),smul_eq_mul]
    ring
  rw [← hc]
  refine le_trans ?_ (setIntegral_mono_set hi (.of_forall fun _ => hn _)
    (.of_forall fun _ hh => hu hh))
  exact integral_mono_ae (integrable_const _) (hi.mono_set hu)
    ((ae_restrict_mem measurableSet_Ioo).mono hl)

theorem focus_lower (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hs : StripEntropy S M) (hc : 0 < c) (hl : s ≤ l) (hl' : l ≤ r) (hy : (1+y)*l ≤ r)
    (h₀ : 0 ≤ y) :
    2*δ * (∫ ρ in Ico s l, ρ * remoteLoss S y c ρ) ≤
      ∫ z in focus s r t η δ, loss S (shadow s r c z) z := by
  let F := focus s r t η δ
  let f := F.indicator fun z => loss S (shadow s r c z) z
  have hw := window_focus s r t η δ
  have hp := shadow_probe s r c
  have hf : Measurable f := (hp.measurable_loss S).indicator hw.measurable
  have hb (z : ℂ) : |f z| ≤ 2*M := by
    by_cases hz : z ∈ F
    · simp only [f, indicator_of_mem hz]
      exact loss_bound hs.site _ _
    simp only [f, indicator_of_notMem hz, abs_zero]
    exact mul_nonneg zero_le_two ((abs_nonneg _).trans (hs.site 0 ∅))
  have hn (z : ℂ) : 0 ≤ f z := by
    by_cases hz : z ∈ F
    · have hlz := h.inner.trans_le (mem_shell.mp hz.1).2
      simp only [f, indicator_of_mem hz]
      exact loss_nonneg hs.submod (hp.window z) (fun hh => hh.2 (mem_ball_self (mul_pos hc hlz)))
    exact (indicator_of_notMem hz _).symm.le
  have hi : IntegrableOn f (Far.layer s r) := by
    have : IsFiniteMeasure (volume.restrict (Far.layer s r)) :=
      isFiniteMeasure_restrict.mpr (Far.window_layer s r).bounded.measure_lt_top.ne
    exact Integrable.of_bound hf.aestronglyMeasurable (2*M)
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have he : (∫ z in Far.layer s r, f z) = ∫ z in F, loss S (shadow s r c z) z := by
    rw [show f = F.indicator (fun z => loss S (shadow s r c z) z) from rfl,
      setIntegral_indicator hw.measurable, inter_eq_right.mpr (show F ⊆ Far.layer s r from fun _ h' => h'.1)]
  rw [← he]
  have hsub : Far.layer s l ⊆ Far.layer s r := sdiff_subset_sdiff_left (ball_subset_ball hl')
  apply le_trans _ (setIntegral_mono_set hi (.of_forall hn) (.of_forall fun _ hh => hsub hh))
  rw [Far.layer_polar h.inner hl hf hb, ← integral_const_mul]
  apply integral_mono_of_nonneg _ (inner_polar h.inner hl hf hb)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with ρ hρ
    have hρ' := h.inner.trans_le hρ.1
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (lower_sector hδ (narrow h hd) hf hb hn ?_) hρ'.le
    intro φ hφ
    have hmem := sector_in h hδ hd ⟨hρ.1,hρ.2.trans_le hl'⟩ hφ
    have hz : capPoint ρ 0 φ ∈ F := hmem
    simp only [f, indicator_of_mem hz]
    have hbig : (1+y)*‖capPoint ρ 0 φ‖ ≤ r := by
      rw [Far.capPoint_norm hρ']
      exact (mul_le_mul_of_nonneg_left hρ.2.le (add_nonneg zero_le_one h₀)).trans hy
    have hx := shadow_le h hs hc hmem.1 hbig
    rwa [Far.capPoint_norm hρ'] at hx
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with ρ hρ
    have hh := h.inner.trans_le hρ.1
    exact mul_nonneg (mul_nonneg two_pos.le hδ.le)
      (mul_nonneg hh.le (remote_nonneg hs.submod hc hh _))

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
