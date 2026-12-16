module

public import UniqueCFT.Analysis.Abel.Kernel

/-! Pointwise uniqueness for a one-sided monotone signal. Equality of
weighted primitives on an open interval determines the values even at
potential jumps, provided the comparison profile is continuous. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set

variable {a b : ℝ} {f : ℝ → ℝ}

private theorem cannot_positive (ha : 0 < a) (hab : a < b)
    (h₁ : IntegrableOn f (Ioo 0 a) ∧ (∫ x in Ioo 0 a, f x) = 0)
    (h₂ : IntegrableOn f (Ioo 0 b) ∧ (∫ x in Ioo 0 b, f x) = 0)
    (hp : ∀ x ∈ Ioo a b, 0 < f x) : False := by
  have hb := ha.trans hab
  have hi := h₂.1.mono_set (Ioo_subset_Ioo ha.le le_rfl)
  have he := intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr h₂.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr h₁.1)
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h₁.2, h₂.2, sub_zero] at he
  have hn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => (hp x hx).le)
  have hpos : 0 < ∫ x in Ioo a b, f x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi, inter_eq_self_of_subset_right]
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    · exact fun x hx => (hp x hx).ne'
  exact hpos.ne he

private theorem neg_primitive (h : IntegrableOn f (Ioo 0 a) ∧ (∫ x in Ioo 0 a, f x) = 0) :
    IntegrableOn (fun x => -f x) (Ioo 0 a) ∧ (∫ x in Ioo 0 a, -f x) = 0 := by
  exact ⟨h.1.neg, by rw [integral_neg, h.2, neg_zero]⟩

/-- Compare on a left and a right neighborhood separately. A strict
discrepancy would give a nonzero weighted integral over one such interval. -/
theorem antitone_eq_of_primitive {D : Set ℝ} {g w : ℝ → ℝ} (hD : IsOpen D)
    (hd : D ⊆ Ioi 0) (hf : AntitoneOn f D) (hg : Continuous g)
    (hw : ∀ x ∈ D, 0 < w x)
    (h : ∀ s ∈ D, IntegrableOn (fun x => (f x - g x) * w x) (Ioo 0 s) ∧
      (∫ x in Ioo 0 s, (f x - g x) * w x) = 0) :
    EqOn f g D := by
  intro x hx
  rcases lt_trichotomy (f x) (g x) with hlt | he | hgt
  · obtain ⟨a, b, ⟨ha, hb⟩, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hD.inter (isOpen_lt continuous_const hg)).mem_nhds
        (show x ∈ D ∩ {u | f x < g u} from ⟨hx, hlt⟩))
    obtain ⟨y, hxy, hyb⟩ := exists_between hb
    have hy := (hu ⟨ha.trans hxy, hyb⟩).1
    apply False.elim
    refine cannot_positive (hd hx) hxy (neg_primitive (h x hx)) (neg_primitive (h y hy)) ?_
    intro v hv
    obtain ⟨hvD, hvlt⟩ := hu ⟨ha.trans hv.1, hv.2.trans hyb⟩
    exact neg_pos.mpr (mul_neg_of_neg_of_pos
      (sub_neg.mpr ((hf hx hvD hv.1.le).trans_lt hvlt)) (hw v hvD))
  · exact he
  · obtain ⟨a, b, ⟨ha, hb⟩, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hD.inter (isOpen_lt hg continuous_const)).mem_nhds
        (show x ∈ D ∩ {u | g u < f x} from ⟨hx, hgt⟩))
    obtain ⟨y, hay, hyx⟩ := exists_between ha
    have hy := (hu ⟨hay, hyx.trans hb⟩).1
    apply False.elim
    refine cannot_positive (hd hy) hyx (h y hy) (h x hx) ?_
    intro v hv
    obtain ⟨hvD, hvlt⟩ := hu ⟨hay.trans hv.1, hv.2.trans hb⟩
    exact mul_pos (sub_pos.mpr (hvlt.trans_le (hf hvD hx hv.2.le))) (hw v hvD)

end UniqueCFT.Abel
end
