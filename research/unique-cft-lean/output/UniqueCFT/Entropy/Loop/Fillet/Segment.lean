module

public import UniqueCFT.Entropy.Loop.Fillet.Remote
import Mathlib.Tactic.Linarith

/-! A common flat reference accounts for the remote part of every
parameter sweep with the same endpoint heights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {M : ℝ} {f : ℝ → ℝ → ℝ} {a b l q H R d e x y T D : ℝ}

private theorem append {g : ℝ → ℝ} (h₁ : a ≤ b) (h₂ : b ≤ D)
    (hi : IntegrableOn g (Ioc a D)) :
    (∫ y in Ioc a D, g y) = (∫ y in Ioc a b, g y) + (∫ y in Ioc b D, g y) := by
  have hd : Disjoint (Ioc a b) (Ioc b D) := disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  rw [←setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right h₂)) (hi.mono_set (Ioc_subset_Ioc_left h₁)),
    Ioc_union_Ioc_eq_Ioc h₁ h₂]

namespace Plateau

variable (h : Plateau f a b R d e)
include h

theorem segment_integrable (hm : SiteBound S M) (l q H T : ℝ) :
    Integrable (fun z : ℝ × ℝ => incoming S f a b l q H (Complex.mk z.2 z.1))
      ((volume.restrict (Ioc d e)).prod (volume.restrict (Ioc (-l) (-T)))) :=
  Integrable.of_bound ((h.measurable_incoming S l q H).comp
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)

theorem column_integrable (hm : SiteBound S M) (l q H : ℝ) :
    IntegrableOn (column S f a b l q H) (Ioc (-l) 0) := by
  let F (z : ℝ × ℝ) := (Ioc (f a z.1) (f b z.1)).indicator
    (fun y => incoming S f a b l q H (Complex.mk z.1 y)) z.2
  have hm' : Measurable F := by
    have hb : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc (f a z.1) (f b z.1)} :=
      (measurableSet_lt ((h.at_time _).comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((h.at_time _).comp measurable_fst))
    exact ((h.measurable_incoming S l q H).comp
      Complex.measurableEquivRealProd.symm.measurable).indicator hb
  have hi : Integrable F ((volume.restrict (Ioc (-l) 0)).prod (volume.restrict (Ioc 0 e))) := by
    refine Integrable.of_bound hm'.aestronglyMeasurable M (.of_forall fun z => ?_)
    unfold F
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact cutPressure_bound hm _ _ _
  refine hi.integral_prod_left.congr (.of_forall fun x => ?_)
  change (∫ y in Ioc 0 e, (Ioc (f a x) (f b x)).indicator
    (fun y => incoming S f a b l q H (Complex.mk x y)) y) = _
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right
    (Ioc_subset_Ioc (h.bounds x).1 (h.bounds x).2)]
  rfl

theorem column_sum (hm : SiteBound S M) (q H : ℝ) (hR : 0 < R) (hT : R ≤ T) (hl : T ≤ l) :
    (∫ x in Ioc (-l) 0, column S f a b l q H x) =
      (∫ y in Ioc d e, segment S f a b l q H T y) +
      (∫ x in Ioc (-T) 0, column S f a b l q H x) := by
  rw [append (neg_le_neg hl) (neg_nonpos.mpr (hR.le.trans hT)) (h.column_integrable hm l q H)]
  apply congrArg (· + _)
  unfold segment
  rw [integral_integral_swap (h.segment_integrable hm l q H T)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hh := h.distant (hx.2.trans (neg_le_neg hT))
  simp only [column,hh.1,hh.2]

theorem segment_total (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (q H : ℝ) (hR : 0 < R) (hT : R ≤ T) (l : ℝ) (hD : e ≤ D) :
    (∫ y in Ioc d e, segment S f a b l q H T y) -
      (block S l q H e (-l) (-T) - block S l q H d (-l) (-T)) ∈
        Icc 0 (toll S l q H T R D) := by
  have hi : IntegrableOn (segment S f a b l q H T) (Ioc d e) := (h.segment_integrable hm l q H T).integral_prod_left
  have hj := block_integrable hm l q H e (-l) (-T)
  have hk := toll_integrable hm l q H T R D
  have hh := Ioc_subset_Ioc h.shift_nonneg hD
  have hu : ∀ᵐ y ∂volume.restrict (Ioc d e),
      segment S f a b l q H T y - (∫ x in Ioc (-l) (-T), P S l q H y x) ∈
        Icc 0 (∫ x in Ioc (-l) (-T), P S (l-R) (q+R) H y (x+R) - P S l q H y x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne e)] with y hy hy'
    exact h.segment_bound hs hm he q H hR hT ⟨hy.1.le,hy.2.lt_of_ne hy'⟩ l
  unfold block
  rw [append h.shift_nonneg h.rise_le hj,add_sub_cancel_left,
    ←integral_sub hi (hj.mono_set (Ioc_subset_Ioc_left h.shift_nonneg))]
  refine ⟨integral_nonneg_of_ae (hu.mono fun _ h' => h'.1),?_⟩
  exact (integral_mono_ae (hi.sub (hj.mono_set (Ioc_subset_Ioc_left h.shift_nonneg)))
    (hk.mono_set hh) (hu.mono fun _ h' => h'.2)).trans
    (setIntegral_mono_set hk (.of_forall fun _ => integral_nonneg
      (fun _ => toll_nonneg hs hm he hR _ _ _ _ _)) (.of_forall fun _ h' => hh h'))

end Plateau
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
