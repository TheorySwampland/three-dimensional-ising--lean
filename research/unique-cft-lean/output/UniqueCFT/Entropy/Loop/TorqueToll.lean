module

public import UniqueCFT.Entropy.Loop.TorqueSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two terminal arms can choose the same, arbitrarily small,
slope perturbation so that both end contributions go to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux.Arm

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable (b : Arm) {L M D : ℝ} {S : Finset Site → ℝ}

def toll (S : Finset Site → ℝ) (L q : ℝ) :=
  ∫ s in Ioo 0 L, s*b.test S L (b.point q s)

theorem integrable_weights (hm : SiteBound S M) (hL : 0 < L) :
    Integrable (fun p : ℝ × ℝ => p.2*b.test S L (b.point p.1 p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo 0 L))) := by
  have h : Measurable (b.test S L) :=
    (b.chart.frame L).measurable_pair S b.measurable_time
  apply Integrable.of_bound (measurable_snd.mul
    (h.comp b.measured_point)).aestronglyMeasurable (L*(M+M))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos hp.1]
  exact mul_le_mul hp.2.le (Panel.pair_bound hm _ _ _ _ _) (abs_nonneg _) hL.le

theorem integrable_toll (hm : SiteBound S M) (hL : 0 < L) :
    IntegrableOn (b.toll S L) (Ioo (0:ℝ) 1) :=
  (b.integrable_weights hm hL).integral_prod_left

theorem toll_nonneg (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (L q : ℝ) : 0 ≤ b.toll S L q := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  exact mul_nonneg hs'.1.le ((b.chart.frame L).pair_nonneg hs hm he b.measurable_time _)

theorem toll_average (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hL : 0 < L) (hd : Panel.Budget S (Panel.Chart.aperture b.K) D) :
    (∫ q in Ioo (0:ℝ) 1, b.toll S L q) ≤ D * (1+Real.log (2+L)) := by
  have hi := b.integrable_weights hm hL
  unfold toll
  erw [integral_integral_swap hi,←b.integral_panel
    ((b.chart.frame L).integrable_pair hm b.measurable_time),
    (b.chart.frame L).integral_pair hs ht hm b.measurable_time (b.untied L)]
  exact hd L hL _ _ _ (b.chart.frame L)

variable {b}

theorem select {g : ℝ → ℝ} {δ C : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hi : IntegrableOn g (Ioo (0:ℝ) 1)) (hn : ∀ x, 0 ≤ g x)
    (hu : (∫ x in Ioo (0:ℝ) 1, g x) < δ*C) :
    ∃ q ∈ Ioo 0 δ, g q ≤ C := by
  by_contra! hh
  have ht : Ioo 0 δ ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right hδ.2
  have he := setIntegral_mono_set hi (Eventually.of_forall hn) ht.eventuallySubset
  have hq : (∫ _ : ℝ in Ioo 0 δ, C) ≤ ∫ x in Ioo 0 δ, g x := by
    apply integral_mono_ae (integrable_const _) (hi.mono_set ht)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h => (hh _ h).le
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hδ.1.le,smul_eq_mul] at hq
  exact hu.not_ge (hq.trans he)

theorem small_toll {b c : Arm} {D E : ℝ} (hs : Submodular S)
    (ht : TranslationInvariant S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hd : Panel.Budget S (Panel.Chart.aperture b.K) D)
    (hf : Panel.Budget S (Panel.Chart.aperture c.K) E)
    {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L)
    (h : (D+E)*(1+Real.log (2+L)) < δ*(δ*L)) :
    ∃ q ∈ Ioo 0 δ, b.toll S L q ≤ δ*L ∧ c.toll S L q ≤ δ*L := by
  have hp := b.toll_nonneg hs hm he L
  have hq := c.toll_nonneg hs hm he L
  have hi := b.integrable_toll hm hL
  have hj := c.integrable_toll hm hL
  have hl : (∫ x in Ioo (0:ℝ) 1, b.toll S L x + c.toll S L x) < δ*(δ*L) := by
    rw [integral_add hi hj]
    rw [add_mul] at h
    exact (add_le_add (b.toll_average hs ht hm hL hd) (c.toll_average hs ht hm hL hf)).trans_lt h
  obtain ⟨x,hx,hxx⟩ := select hδ (hi.add hj) (fun x => add_nonneg (hp x) (hq x)) hl
  exact ⟨x,hx,(le_add_of_nonneg_right (hq x)).trans hxx,(le_add_of_nonneg_left (hp x)).trans hxx⟩

end UniqueCFT.Entropy.Sweep.Flux.Arm
end
