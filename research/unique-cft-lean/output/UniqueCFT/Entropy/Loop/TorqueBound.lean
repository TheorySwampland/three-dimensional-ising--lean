module

public import UniqueCFT.Entropy.Loop.TorqueSweep
public import UniqueCFT.Entropy.TubeStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A horizontal translation acts in a finite-height strip. The interface
information across its two halves grows sublinearly with the strip
length, by cancellation of the two strip entropy rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M Y a b C : ℝ} {A B W : Set ℂ}

def chart (f : ℝ → ℝ) := {z : ℂ | f z.im < z.re}

theorem measurable_chart {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet (chart f) :=
  measurableSet_lt (hf.comp Complex.measurable_im) Complex.measurable_re

def slab (Y a b : ℝ) := strip Y (-a) b

def cost (S : Finset Site → ℝ) (Y a b : ℝ) (A : Set ℂ) :=
  average S (A ∩ slab Y a b)

def gap (S : Finset Site → ℝ) (Y a b : ℝ) (A B : Set ℂ) :=
  cost S Y a b A + cost S Y a b B - cost S Y a b (A ∩ B) - cost S Y a b (A ∪ B)

theorem average_empty (h : S ∅ = 0) : average S ∅ = 0 := by
  have he (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
    ext i
    simp only [mem_sites Bornology.isBounded_empty, notMem_empty, Finset.notMem_empty]
  simp [average, he, h]

theorem gap_lower (hs : Submodular S) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (Y a b : ℝ) : 0 ≤ gap S Y a b A B := by
  have hw : Window (slab Y a b) := window_strip _ _ _
  have ht := average_submodular hs (clip_window hw ha) (clip_window hw hb)
  rw [← union_inter_distrib_right,
    show (A ∩ slab Y a b) ∩ (B ∩ slab Y a b) = (A ∩ B) ∩ slab Y a b by ext; simp; tauto] at ht
  unfold gap cost
  linarith only [ht]

theorem split (hs : Submodular S) (h₀ : S ∅ = 0) (ha : Window A) (hb : Window B)
    (hw : Window W) (ha' : A ⊆ W) (hb' : B ⊆ W) :
    average S A + average S B - average S (A ∩ B) - average S (A ∪ B) ≤
      average S (W \ B) + average S B - average S W := by
  have h₁ := average_submodular hs (ha.sdiff hb) (ha.inter hb)
  rw [show A \ B ∩ (A ∩ B) = ∅ by ext; simp,
    show A \ B ∪ A ∩ B = A by ext; simp, average_empty h₀] at h₁
  have h₂ := average_submodular hs (hw.sdiff hb) (ha.union hb)
  have hi : W \ B ∩ (A ∪ B) = A \ B := by
    ext z
    simp only [Set.mem_sdiff,mem_inter_iff,mem_union]
    have := @ha' z
    tauto
  have hu : (W \ B) ∪ (A ∪ B) = W := by
    ext z
    simp only [Set.mem_sdiff,mem_union]
    have := @ha' z
    have := @hb' z
    grind
  rw [hi,hu] at h₂
  linarith only [h₁,h₂]

theorem average_strip (ht : TranslationInvariant S) (Y a b : ℝ) :
    average S (strip Y a b) = stripCost S (2*Y) (b-a) := by
  rw [stripCost, mul_div_cancel_left₀ _ two_ne_zero]
  apply average_translate ht (window_strip _ _ _) (window_strip _ _ _) (Complex.mk (-a) 0)
  intro z
  simp only [mem_strip,Complex.add_re,Complex.add_im,zero_add]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem near_average (hm : SiteBound S M) (ha : Window A) (hb : Window B) (hw : Window W)
    (he : ∀ z, z ∉ W → (z ∈ A ↔ z ∈ B)) :
    average S A ≤ average S B + 2 * volume.real W * M := by
  have ht : A \ B ⊆ W := fun z hz => by
    by_contra hn
    exact hz.2 ((he z hn).mp hz.1)
  have hs : B \ A ⊆ W := fun z hz => by
    by_contra hn
    exact hz.2 ((he z hn).mpr hz.1)
  have hq := average_abs_sub_le hm ha hb
  have hu := measureReal_mono (μ := volume) ht hw.bounded.measure_lt_top.ne
  have hv := measureReal_mono (μ := volume) hs hw.bounded.measure_lt_top.ne
  have hn := (abs_nonneg _).trans (hm 0 ∅)
  have hl := mul_le_mul_of_nonneg_right (add_le_add hu hv) hn
  linarith only [hl,(abs_le.mp hq).2]

theorem gap_upper (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (h₀ : S ∅ = 0) (ha : MeasurableSet A) {f : ℝ → ℝ} (hf : Measurable f)
    (hC : ∀ y : ℝ, |y| < Y → |f y| < C) (ha' : 0 < a) (hb' : 0 < b) :
    gap S Y a b A (chart f) ≤ stripCost S (2*Y) a + stripCost S (2*Y) b -
      stripCost S (2*Y) (a+b) + 4 * volume.real (slab Y C C) * M := by
  have hw : Window (slab Y a b) := window_strip _ _ _
  have hv : Window (slab Y C C) := window_strip _ _ _
  have hg := clip_window hw (measurable_chart hf)
  have h := split hs h₀ (clip_window hw ha) hg hw inter_subset_right inter_subset_right
  rw [← union_inter_distrib_right,show (A ∩ slab Y a b) ∩ (chart f ∩ slab Y a b) =
    (A ∩ chart f) ∩ slab Y a b by ext; simp; tauto] at h
  have he (z : ℂ) (hn : z ∉ slab Y C C) : |z.im| < Y →
      ((z.re ≤ -C ∧ z.re < 0 ∧ z ∉ chart f) ∨ (C ≤ z.re ∧ 0 < z.re ∧ z ∈ chart f)) := by
    intro hy
    have hx := abs_lt.mp (hC _ hy)
    have hx' : z.re ≤ -C ∨ C ≤ z.re := by
      by_contra! h'
      exact hn ⟨hy,h'⟩
    rcases hx' with hx' | hx'
    · exact Or.inl ⟨hx',by linarith,(hx'.trans hx.1.le).not_gt⟩
    exact Or.inr ⟨hx',by linarith,by change f z.im < z.re; linarith⟩
  have h₁ := near_average hm (hw.sdiff hg) (window_strip Y (-a) 0) hv (by
    intro z hn
    have hx := he z hn
    simp only [slab,mem_strip,Set.mem_sdiff,mem_inter_iff]
    grind)
  have h₂ := near_average hm hg (window_strip Y 0 b) hv (by
    intro z hn
    have hx := he z hn
    simp only [slab,mem_strip,mem_inter_iff]
    grind)
  rw [average_strip ht, zero_sub,neg_neg] at h₁
  rw [average_strip ht,sub_zero] at h₂
  have hw' : average S (slab Y a b) = stripCost S (2*Y) (a+b) := by
    rw [slab,average_strip ht,sub_neg_eq_add,add_comm b]
  unfold gap cost
  linarith only [h,h₁,h₂,hw']

end UniqueCFT.Entropy.Sweep.Flux
end
