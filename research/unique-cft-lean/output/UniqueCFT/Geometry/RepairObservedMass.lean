module

public import UniqueCFT.Geometry.RepairObservedField

/-! Interior pressure costs remain finite under any compact test of
the scale, radii and cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FieldObservation

open Real Filter Set MeasureTheory RepairField FourArc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → RepairField}
  {s R r β : Ω → ℝ} {p : Ω → Plane} (h : FieldObservation μ F)

include h

theorem middle (hp : Measurable p) (hs : Observed μ s) (hb : Observed μ β) (u v : Plane) :
    Observed μ (fun x => ((F x).middle (p x) u v (s x) (β x)).mass) := by
  let H : Ω → ℝ → ℝ := fun x t => |((F x).middle (p x) u v (s x) (β x)).density t|
  have he (x : Ω) : ((F x).middle (p x) u v (s x) (β x)).mass =
      ∫ t in Ioc (0 : ℝ) 1, H x t := (setIntegral_congr_set Ioc_ae_eq_Icc).symm
  simp_rw [he]
  apply (Observed.const μ (1 : ℝ)).window
  · have hq : Measurable (fun x => fraction u v (s x) (β x)) :=
      (hs.sign.measurable.mul hb.half.measurable).div_const _
    let A := {w : Ω × ℝ | w.2 ∈ Ioc (fraction u v (s w.1) (β w.1))
      (1 - fraction u v (s w.1) (β w.1))}
    have ha : MeasurableSet A := (measurableSet_lt (hq.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub (hq.comp measurable_fst)))
    have hz : Measurable (fun w : Ω × ℝ => arcPath (p w.1) u v (s w.1) w.2) := by
      have ht : Continuous (arcAngle u v) := by unfold arcAngle; fun_prop
      have hn : Continuous normal := continuous_sin.prodMk continuous_cos
      exact (hp.comp measurable_fst).add ((hs.measurable.comp measurable_fst).smul
        (((hn.comp ht).measurable.comp measurable_snd).sub measurable_const))
    exact continuous_abs.measurable.comp
      (((h.measurable_deficit hs.measurable hz).const_mul (-(angle v - angle u))).indicator ha)
  obtain ⟨C, hc, hC⟩ := h.deficit_bound hs
  refine ⟨|angle v - angle u| * C, by positivity, ?_⟩
  filter_upwards [hC] with x hx t
  simp only [H, RepairField.middle, abs_abs]
  by_cases ht : t ∈ Ioc (fraction u v (s x) (β x)) (1 - fraction u v (s x) (β x))
  · rw [indicator_of_mem ht, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hx _) (abs_nonneg _)
  rw [indicator_of_notMem ht, abs_zero]
  positivity

theorem cost (hR : Observed μ R) (hr : Observed μ r) (hb : Observed μ β)
    (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (a : ℝ) :
    Observed μ (fun x => ((F x).sample (h₁ x) (h₂ x) a (β x)).cost) := by
  have hX := hR.measurable
  have hY := hr.measurable
  have hp : Measurable (fun x => p₀ (R x) (r x) a) := by unfold p₀; fun_prop
  have hq : Measurable (fun x => p₁ (R x) (r x) a) := by unfold p₁ arcEnd; fun_prop
  have hu : Measurable (fun x => p₂ (R x) (r x) a) := by unfold p₂ arcEnd; fun_prop
  have hv : Measurable (fun x => p₃ (R x) (r x) a) := by unfold p₃ arcEnd; fun_prop
  exact (hR.add hr).mul ((((h.middle hp hr hb (n₀ a) (n₁ a)).add
    (h.middle hq hR.neg hb (n₁ a) (n₂ a))).add (h.middle hu hr hb (n₂ a) (n₃ a))).add
    (h.middle hv hR.neg hb (n₃ a) (n₄ a)))

end UniqueCFT.Geometry.FieldObservation
end
