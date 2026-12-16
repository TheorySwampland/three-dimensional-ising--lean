module

public import UniqueCFT.Entropy.Loop.TorqueShift
public import UniqueCFT.Entropy.Loop.ForceHalf
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Exact equality of the two horizontal pressure readings on every
fixed-height strip. No decay of conditional information is used in
this finite-height identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter TwoSided
open scoped Topology

theorem TwoSided.Untied.mono {t : ℂ → ℝ} {A B : Set ℂ} (h : Untied B t)
    (hs : A ⊆ B) : Untied A t := by
  have hu := ae_mono (Measure.restrict_mono hs (le_refl volume)) h
  filter_upwards [hu] with z hz
  filter_upwards [hz] with a ha i hi hm
  exact ha i hi (hs hm)

namespace Flux

variable {S : Finset Site → ℝ} {M Y C : ℝ} {f : ℝ → ℝ}

theorem flat_drift (ht : TranslationInvariant S) (Y : ℝ) :
    drift S Y flat = 0 := by
  funext p
  simp only [drift,change,Nat.cast_add,Nat.cast_one,Pi.zero_apply]
  rw [translated ht measurable_flat]
  have he : past flat 1 = flat := by
    ext z
    simp [flat,past]
  rw [he,cost,sub_self]

theorem horizontal_all (f : ℝ → ℝ) : horizontal f univ ∅ = chart f := by
  ext z
  simp [horizontal,chart]

theorem horizontal_low (f : ℝ → ℝ) : horizontal f (Iio 0) ∅ = flat ∩ chart f := by
  ext z
  simp [horizontal,chart,flat]

theorem horizontal_high (f : ℝ → ℝ) : horizontal f (Ici 0) (Iio 0) = flat ∪ chart f := by
  ext z
  simp [horizontal,chart,flat]
  grind

theorem drift_full (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (hf : Measurable f) (hC : ∀ y, |y| < Y → |f y| < C)
    (ho : Untied (active f univ Y) (clock f)) :
    Tendsto (drift S Y (chart f)) atTop (𝓝 (∫ y in Ioo (-Y) Y, readAt S Y f (chart f) y)) := by
  simpa only [horizontal_all,univ_inter] using drift_limit hs ht hm hf hC
    MeasurableSet.univ MeasurableSet.empty (by simp) ho

theorem signed_balance (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (h₀ : S ∅ = 0)
    (hf : Measurable f) (hC : ∀ y, |y| < Y → |f y| < C)
    (hY : 0 < Y) (ho : Untied (active f univ Y) (clock f)) :
    (∫ y in Ioo (-Y) 0, readAt S Y f (flat ∩ chart f) y - readAt S Y f (chart f) y) =
      ∫ y in Ico 0 Y, readAt S Y f (chart f) y - readAt S Y f (flat ∪ chart f) y := by
  have hl := drift_limit hs ht hm hf hC measurableSet_Iio MeasurableSet.empty (by simp)
    (ho.mono (show active f (Iio 0) Y ⊆ _ from fun _ h => ⟨mem_univ _,h.2⟩))
  have hr := drift_limit hs ht hm hf hC measurableSet_Ici measurableSet_Iio
    (Iio_disjoint_Ici le_rfl).symm
    (ho.mono (show active f (Ici 0) Y ⊆ _ from fun _ h => ⟨mem_univ _,h.2⟩))
  rw [horizontal_low, show Iio 0 ∩ Ioo (-Y) Y = Ioo (-Y) 0 by ext; simp; grind] at hl
  rw [horizontal_high, show Ici 0 ∩ Ioo (-Y) Y = Ico 0 Y by ext; simp; grind] at hr
  have hq := drift_full hs ht hm hf hC ho
  have he := (hq.sub hl).sub hr
  have hf' := measurable_chart hf
  have he' := gap_change_zero hs ht hp hm h₀ hY measurable_flat hf hC
    (he.congr' (Eventually.of_forall fun p => by
      have hz := congrFun (flat_drift ht Y) p
      simp only [drift,change,gap,Pi.zero_apply] at hz ⊢
      linarith only [hz]))
  have hi := integrable_readAt hm Y hf hf'
  have hi' := integrable_readAt hm Y hf (measurable_flat.inter hf')
  have hi'' := integrable_readAt hm Y hf (measurable_flat.union hf')
  have hd : Disjoint (Ioo (-Y) 0) (Ico 0 Y) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
  have hu : Ioo (-Y) 0 ∪ Ico 0 Y = Ioo (-Y) Y := by ext; simp; grind
  have h₁ : Ioo (-Y) 0 ⊆ Ioo (-Y) Y := subset_union_left.trans_eq hu
  have h₂ : Ico 0 Y ⊆ Ioo (-Y) Y := subset_union_right.trans_eq hu
  rw [←hu,setIntegral_union hd measurableSet_Ico (hi.mono_set h₁) (hi.mono_set h₂)] at he'
  rw [integral_sub (hi'.mono_set h₁) (hi.mono_set h₁),
    integral_sub (hi.mono_set h₂) (hi''.mono_set h₂)]
  linarith only [he']

theorem horizontal_balance (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hm : SiteBound S M) (h₀ : S ∅ = 0)
    (hf : Measurable f) (hC : ∀ y, |y| < Y → |f y| < C)
    (hY : 0 < Y) (ho : Untied (active f univ Y) (clock f)) :
    (∫ y in Ioo 0 Y, readAt S Y f (flat ∩ chart f) (-y) - readAt S Y f (chart f) (-y)) =
      ∫ y in Ioo 0 Y, readAt S Y f (chart f) y - readAt S Y f (flat ∪ chart f) y := by
  have he := signed_balance hs ht hp hm h₀ hf hC hY ho
  have hn : -Y ≤ 0 := neg_nonpos.mpr hY.le
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ico_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le hn] at he
  have hf' := intervalIntegral.integral_comp_neg (a := 0) (b := Y)
    (fun y => readAt S Y f (flat ∩ chart f) y - readAt S Y f (chart f) y)
  rw [neg_zero,he,intervalIntegral.integral_of_le hY.le] at hf'
  simpa only [setIntegral_congr_set Ioo_ae_eq_Ioc] using hf'

end Flux
end UniqueCFT.Entropy.Sweep
end
