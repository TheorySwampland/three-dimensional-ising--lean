module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! A variable-length interval over each pair of radii. Translation at
fixed height removes the displacement of an interior reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Real Set MeasureTheory Filter
open scoped NNReal

namespace Slab

abbrev Pair := ℝ × ℝ

def move (κ s : ℝ) : Pair := (κ*s,-(κ*s))

def block (w : Pair → ℝ) (h : ℝ) := {q : Pair × ℝ | q.2 ∈ Ioc 0 (h*w q.1)}

def sample (w : Pair → ℝ) (h κ : ℝ) (f : Pair → ℝ) :=
  (block w h).indicator (fun q => f (q.1 + move κ q.2))

variable {w f : Pair → ℝ} {h κ B : ℝ}

theorem measurable_block (hw : Continuous w) (h : ℝ) : MeasurableSet (block w h) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.mul (hw.measurable.comp measurable_fst)))

theorem measurable_sample (hw : Continuous w) (h κ : ℝ) (hf : Measurable f) :
    Measurable (sample w h κ f) := by
  unfold sample move
  exact (hf.comp (by fun_prop)).indicator (measurable_block hw h)

theorem finite_block (hw : Continuous w) (hc : HasCompactSupport w) (hh : 0 ≤ h) :
    volume (block w h) ≠ ⊤ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hw
  have hs : block w h ⊆ tsupport w ×ˢ Icc 0 (h*C) := by
    intro q hq
    change q.2 ∈ Ioc 0 (h*w q.1) at hq
    have hl := lt_of_lt_of_le hq.1 hq.2
    refine ⟨subset_tsupport _ (Function.mem_support.mpr ?_),hq.1.le,
      hq.2.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC q.1)) hh)⟩
    intro e
    rw [e,mul_zero] at hl
    exact lt_irrefl _ hl
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hs) (hc.prod isCompact_Icc).measure_lt_top)

theorem integrable_sample (hw : Continuous w) (hc : HasCompactSupport w)
    (hh : 0 ≤ h) (κ : ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ B) :
    Integrable (sample w h κ f) (volume.prod volume) := by
  apply (integrable_indicator_iff (measurable_block hw h)).mpr
  have hm : Measurable (fun q : Pair × ℝ => f (q.1 + move κ q.2)) := by
    unfold move
    fun_prop
  exact (integrableOn_const (C := B) (μ := volume) (finite_block hw hc hh)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun q => hb _)

theorem integral_sample (hw : Continuous w) (hc : HasCompactSupport w)
    (hn : ∀ z, 0 ≤ w z) (hh : 0 ≤ h) (κ : ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ B) :
    (∫ q, sample w h κ f q ∂volume.prod volume) =
    ∫ z, ∫ s in (0:ℝ)..(h*w z), f (z + move κ s) := by
  rw [integral_prod _ (integrable_sample hw hc hh κ hf hb)]
  apply integral_congr_ae
  filter_upwards with z
  rw [intervalIntegral.integral_of_le (mul_nonneg hh (hn z)), ← integral_indicator measurableSet_Ioc]
  rfl

theorem stationary (hw : Continuous w) (hc : HasCompactSupport w)
    (hn : ∀ z, 0 ≤ w z) (hh : 0 ≤ h) (hf : Measurable f) (hb : ∀ z, |f z| ≤ B) :
    (∫ q, sample w h 0 f q ∂volume.prod volume) = h * ∫ z, w z * f z := by
  rw [integral_sample hw hc hn hh _ hf hb, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hz (s : ℝ) : move 0 s = 0 := by ext <;> simp [move]
  simp only [hz, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

theorem move_order (hw : Continuous w) (hc : HasCompactSupport w)
    {a b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hf : Measurable f) (hu : ∀ z, |f z| ≤ B)
    (he : ∀ z s, sample w a 0 f (z,s) ≤ sample w h κ f (z - move κ s,s) ∧
      sample w h κ f (z - move κ s,s) ≤ sample w b 0 f (z,s)) :
    (∫ q, sample w a 0 f q ∂volume.prod volume) ≤
      (∫ q, sample w h κ f q ∂volume.prod volume) ∧
    (∫ q, sample w h κ f q ∂volume.prod volume) ≤
      (∫ q, sample w b 0 f q ∂volume.prod volume) := by
  have : Measure.IsAddRightInvariant (volume : Measure Pair) :=
    show Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ)) from inferInstance
  have ia := integrable_sample hw hc ha 0 hf hu
  have ib := integrable_sample hw hc hb 0 hf hu
  have ih := integrable_sample hw hc hh κ hf hu
  rw [integral_prod_symm _ ia, integral_prod_symm _ ih, integral_prod_symm _ ib]
  have hs : ∀ᵐ s : ℝ, (∫ z, sample w a 0 f (z,s)) ≤ (∫ z, sample w h κ f (z,s)) ∧
      (∫ z, sample w h κ f (z,s)) ≤ (∫ z, sample w b 0 f (z,s)) := by
    filter_upwards [ia.prod_left_ae,ih.prod_left_ae,ib.prod_left_ae] with s i j k
    have ht : Integrable (fun z => sample w h κ f (z - move κ s,s)) :=
      (measurePreserving_add_right volume (-(move κ s))).integrable_comp_of_integrable j
    rw [← integral_sub_right_eq_self (fun z => sample w h κ f (z,s)) (move κ s)]
    exact ⟨integral_mono i ht (fun z => (he z s).1), integral_mono ht k (fun z => (he z s).2)⟩
  exact ⟨integral_mono_ae ia.integral_prod_right ih.integral_prod_right (hs.mono fun _ e => e.1),
    integral_mono_ae ih.integral_prod_right ib.integral_prod_right (hs.mono fun _ e => e.2)⟩

end Slab
end UniqueCFT.Geometry.Roll
end
