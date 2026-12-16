module

public import UniqueCFT.Entropy.Loop.Fillet.Window
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A vertical integral on the swept graph is equal to a parameter
integral with the exact normal flux. The last arrival convention is
immaterial where the velocity vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

def column (S : Finset Site → ℝ) (f : ℝ → ℝ → ℝ) (a b l q H x : ℝ) :=
  ∫ y in Ioc (f a x) (f b x), incoming S f a b l q H (Complex.mk x y)

def edgeCost (S : Finset Site → ℝ) (V : Set ℂ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :=
  cutPressure S V (under f t) (Complex.mk x (f t x))

namespace Path

variable {S : Finset Site → ℝ} {f : ℝ → ℝ → ℝ} {a b l q H t x v : ℝ}

private theorem constant_derivative {u : ℝ → ℝ} {s : ℝ} (ht : t < s)
    (hd : HasDerivAt u v t) (he : ∀ w ∈ Icc t s, u w = u t) : v = 0 := by
  have h := uniqueDiffOn_Icc ht t (left_mem_Icc.mpr ht.le)
  have hu := (hasDerivWithinAt_const t (Icc t s) (u t)).congr he rfl
  exact (hd.hasDerivWithinAt.derivWithin h).symm.trans (hu.derivWithin h)

variable (h : Path f a b)
include h

theorem ends (x : ℝ) : f a x ≤ f b x :=
  h.increasing x (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order

theorem entry_at (hx : x ∈ Ioo (-l) 0) (ht : t ∈ Ioo a b)
    (hd : HasDerivAt (fun w => f w x) v t) (hv : v ≠ 0) :
    entry f a b l (Complex.mk x (f t x)) = t := by
  have hu := Ioo_subset_Icc_self ht
  have ha := h.increasing x (left_mem_Icc.mpr h.order) hu ht.1.le
  have strict {s : ℝ} (hs : s ∈ Icc a b) (hs' : t < s) : f t x < f s x := by
    refine lt_of_le_of_ne (h.increasing x hu hs hs'.le) fun he => hv ?_
    apply constant_derivative hs' hd
    intro w hw
    have hw' : w ∈ Icc a b := ⟨ht.1.le.trans hw.1,hw.2.trans hs.2⟩
    exact le_antisymm ((h.increasing x hw' hs hw.2).trans_eq he.symm)
      (h.increasing x hu hw' hw.1)
  have hz : Complex.mk x (f t x) ∈ band f a b l :=
    ⟨hx,ha,strict (right_mem_Icc.mpr h.order) ht.2⟩
  obtain ⟨hs,he⟩ := h.entry_mem hz
  exact le_antisymm (le_of_not_gt fun h' => (strict hs h').ne he.symm)
    (le_of_not_gt fun h' => lt_irrefl _ ((h.entry_lt hz hu).mp h'))

theorem vertical (S : Finset Site → ℝ) (q H : ℝ) (hx : x ∈ Ioo (-l) 0)
    {g : ℝ → ℝ} (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun w => f w x) (g t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    column S f a b l q H x =
      ∫ t in Ioc a b, g t * edgeCost S (W l q H) f t x := by
  let Q y := incoming S f a b l q H (Complex.mk x y)
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := b) (f := fun t => f t x) (f' := g) (g := Q)
    (by rw [uIcc_of_le h.order]; exact h.continuous x)
    (by rw [min_eq_left h.order,max_eq_right h.order]; exact hd)
    (by rw [min_eq_left h.order,max_eq_right h.order]; exact hn)
  rw [intervalIntegral.integral_of_le h.order,intervalIntegral.integral_of_le (h.ends x)] at hi
  refine hi.symm.trans ?_
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  by_cases hg : g t = 0
  · simp only [hg,mul_zero,zero_mul]
  simp only [Function.comp_apply,Q,incoming,h.entry_at hx ht (hd t ht) hg,edgeCost,mul_comm]

theorem plane (l : ℝ) {g : ℂ → ℝ} (hi : IntegrableOn g (band f a b l)) :
    (∫ z in band f a b l, g z) =
      ∫ x in Ioc (-l) 0, ∫ y in Ioc (f a x) (f b x), g (Complex.mk x y) := by
  let F := (band f a b l).indicator g ∘ Complex.measurableEquivRealProd.symm
  have hj : Integrable F (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
        (hi.integrable_indicator (h.strip l))
  have he : (∫ z in band f a b l, g z) = ∫ p, F p ∂volume.prod volume := by
    rw [←integral_indicator (h.strip l),←Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  rw [he,integral_prod F hj,integral_Ioc_eq_integral_Ioo,←integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo (-l) 0
  · rw [indicator_of_mem hx,←integral_Ico_eq_integral_Ioc,←integral_indicator measurableSet_Ico]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (band f a b l).indicator g (Complex.mk x y) = _
    simp only [indicator,band,mem_ofPred,hx,true_and]
  rw [indicator_of_notMem hx]
  exact integral_eq_zero_of_ae (.of_forall fun y =>
    indicator_of_notMem (show Complex.mk x y ∉ band f a b l from fun hz => hx hz.1) g)

theorem columns {M : ℝ} (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hq : 0 < q) (hf : ∀ x, 0 ≤ f a x ∧ f b x < H) (l : ℝ) :
    cutEntropy S (W l q H) (under f b) - cutEntropy S (W l q H) (under f a) =
      ∫ x in Ioc (-l) 0, column S f a b l q H x := by
  rw [h.sweep hs ht hm hq hf l]
  apply h.plane
  have hu : band f a b l ⊆ W l q H := by
    intro z hz
    exact ⟨hz.1.1,hz.1.2.trans hq,(abs_of_nonneg ((hf z.re).1.trans hz.2.1)).trans_lt
      (hz.2.2.trans (hf z.re).2)⟩
  have : IsFiniteMeasure (volume.restrict (band f a b l)) :=
    isFiniteMeasure_restrict.mpr ((window_W _ _ _).bounded.subset hu).measure_lt_top.ne
  exact Integrable.of_bound (h.measurable_incoming S l q H).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)

end Path
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
