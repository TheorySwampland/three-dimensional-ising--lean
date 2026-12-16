module

public import UniqueCFT.Entropy.Loop.TorqueBand

/-! The horizontal advance has unit thickness in every active row. Its
bulk entropy change is exactly the integral over those rows of the
lower pressure on the graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M Y C : ℝ} {U V : Set ℝ} {f : ℝ → ℝ}
    {A B : Set ℂ}

theorem over_active (hu : MeasurableSet U) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) {g : ℝ → ℝ}
    (hg : Measurable g) (hm : ∀ y, |g y| ≤ M) :
    (∫ z in active f U Y, g z.im) = ∫ y in U ∩ Ioo (-Y) Y, g y := by
  let A := active f U Y
  let q := A.indicator (fun z : ℂ => g z.im) ∘ Complex.measurableEquivRealProd.symm
  have ha := active_window hu hf hC
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hi : IntegrableOn (fun z : ℂ => g z.im) A :=
    Integrable.of_bound (hg.comp Complex.measurable_im).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hm _)
  have hq : Integrable q (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        (hi.integrable_indicator ha.measurable)
  rw [←integral_indicator ha.measurable,←Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ p, q p ∂volume.prod volume) = _
  rw [integral_prod_symm q hq,←integral_indicator (hu.inter measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U ∩ Ioo (-Y) Y
  · rw [indicator_of_mem hy]
    have he (x : ℝ) : q (x,y) = (Ioc (f y - 1) (f y)).indicator (fun _ => g y) x := by
      simp only [q,A,Function.comp_apply,Complex.measurableEquivRealProd_symm_apply,
        active,indicator,mem_ofPred,hy.1,abs_lt.mpr hy.2,true_and]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      sub_sub_cancel,max_eq_left zero_le_one,one_smul]
  rw [indicator_of_notMem hy]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hn : Complex.mk x y ∉ A := fun h => hy ⟨h.1,abs_lt.mp h.2.1⟩
  exact indicator_of_notMem hn _

def readAt (S : Finset Site → ℝ) (Y : ℝ) (f : ℝ → ℝ) (B : Set ℂ) (y : ℝ) :=
  inside S (B ∩ window Y) (Complex.mk (f y) y)

theorem measurable_readAt (S : Finset Site → ℝ) (Y : ℝ) (hf : Measurable f)
    (hb : MeasurableSet B) : Measurable (readAt S Y f B) := by
  apply measurable_inside S (K := fun _ => B ∩ window Y)
    (measurable_snd (hb.inter (measurable_window Y)))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk measurable_id')

theorem integrable_readAt (hm : SiteBound S M) (Y : ℝ) (hf : Measurable f)
    (hb : MeasurableSet B) :
    IntegrableOn (readAt S Y f B) (Ioo (-Y) Y) :=
  Integrable.of_bound (measurable_readAt S Y hf hb).aestronglyMeasurable M
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact inside_bound hm _ _)

theorem integral_history (hm : SiteBound S M) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    (∫ z in active f U Y,
      inside S (history (active f U Y) (horizontal f U V ∩ window Y) (clock f) z) z) =
      ∫ y in U ∩ Ioo (-Y) Y, readAt S Y f (horizontal f U V) y := by
  rw [←over_active hu hf hC (measurable_readAt S Y hf (measurable_horizontal hf hu hv))
    (fun _ => inside_bound hm _ _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (active_window hu hf hC).measurable] with z hz
  rw [past_history hz]
  have he (w : ℂ) : w + (clock f z : ℂ) ∈ horizontal f U V ∩ window Y ↔
      w ∈ past (horizontal f U V) (clock f z) ∩ window Y := by
    simp [window,past]
  rw [←inside_translate S _ he z]
  have he' : z + (clock f z : ℂ) = Complex.mk (f z.im) z.im := by
    apply Complex.ext <;> simp [clock]
  rw [he']
  rfl

def drift (S : Finset Site → ℝ) (Y : ℝ) (B : Set ℂ) :=
  change fun a b => cost S Y a b B

theorem drift_limit (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (hf : Measurable f) (hC : ∀ y, |y| < Y → |f y| < C)
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hd : Disjoint U V)
    (ho : Untied (active f U Y) (clock f)) :
    Tendsto (drift S Y (horizontal f U V)) atTop
      (𝓝 (∫ y in U ∩ Ioo (-Y) Y, readAt S Y f (horizontal f U V) y)) := by
  have hB := measurable_horizontal hf hu hv
  have hx := disjoint_active hd Y f
  have hw := active_window hu hf hC
  have h := tendsto_sweep (t := clock f) hs ht hm hw (hB.inter (measurable_window Y)) hx
    ((hf.comp Complex.measurable_im).sub Complex.measurable_re) ho
      (show (horizontal f U V ∩ window Y) ∪ active f U Y ⊆ window Y by
        rw [unite_active]; exact inter_subset_right)
  rw [integral_history hm hf hC hu hv] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  have h₁ : window Y ∩ exhaust Y p = exhaust Y p :=
    inter_eq_self_of_subset_right (fun _ h => h.1)
  rw [unite_active,inter_assoc,h₁,inter_assoc,h₁]
  simp only [drift,change,Nat.cast_add,Nat.cast_one]
  rw [translated ht hB]
  rfl

end UniqueCFT.Entropy.Sweep.Flux
end
