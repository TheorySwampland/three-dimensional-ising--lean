module

public import UniqueCFT.Geometry.RepairField
public import UniqueCFT.Geometry.RepairObservation

/-! At a fixed mesh the common bound for the physical and disk
pressures controls each contact moment and the four interior masses.
The sample-dependent cutoffs are included in the measurability proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Filter Set MeasureTheory RepairField

variable {Ω : Type*} [MeasurableSpace Ω]

structure FieldObservation (μ : Measure Ω) (F : Ω → RepairField) : Prop where
  value : Measurable (fun p : Ω × Plane => (F p.1).value p.2)
  disk : Measurable (fun p : Ω × ℝ => (F p.1).disk p.2)
  straight : Observed μ (fun x => (F x).straight)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, (∀ z, |(F x).value z| ≤ C) ∧ ∀ t, |(F x).disk t| ≤ C

namespace FieldObservation

variable {μ : Measure Ω} {F : Ω → RepairField} {s β : Ω → ℝ}
    {p : Ω → Plane} (h : FieldObservation μ F)

include h

theorem bulk (hs : Observed μ s) : Observed μ (fun x => (F x).bulk (s x)) := by
  have hd : Observed μ (fun x => (F x).disk (s x)) := by
    obtain ⟨C, _, hc⟩ := h.bound
    exact ⟨h.disk.comp (measurable_id.prodMk hs.measurable), C, hc.mono fun _ hx => hx.2 _⟩
  exact (hs.mul hd).sub h.straight

theorem measurable_deficit (hs : Measurable s) {z : Ω × ℝ → Plane} (hz : Measurable z) :
    Measurable (fun p : Ω × ℝ => (F p.1).deficit (s p.1) (z p)) := by
  have hu : Measurable (fun p : Ω × ℝ => s p.1) := hs.comp measurable_fst
  have hv := continuous_abs.measurable.comp hu
  exact (hv.mul (h.disk.comp (measurable_fst.prodMk hv))).sub
    (hu.mul (h.value.comp (measurable_fst.prodMk hz)))

theorem deficit_bound (hs : Observed μ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ∀ z, |(F x).deficit (s x) z| ≤ C := by
  obtain ⟨C, hc, hC⟩ := h.bound
  obtain ⟨D, hd, hD⟩ := hs.nonneg_bound
  refine ⟨D * C + D * C, by positivity, ?_⟩
  filter_upwards [hC, hD] with x hx hy z
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_abs, abs_mul]
  exact add_le_add (mul_le_mul hy (hx.2 _) (abs_nonneg _) hd)
    (mul_le_mul hy (hx.1 _) (abs_nonneg _) hd)

theorem angular (hp : Measurable p) (hs : Observed μ s) (hb : Observed μ β)
    (θ δ : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (hk' : ∀ t, |k t| ≤ 1) :
    Observed μ (fun x => ∫ t in Ioc 0 (β x / 2),
      k t * (F x).deficit (s x) (position (p x) θ (s x) δ t)) := by
  have hz : Measurable (fun w : Ω × ℝ => position (p w.1) θ (s w.1) δ w.2) := by
    have ha : Measurable (fun w : Ω × ℝ => θ + δ * Real.sign (s w.1) * w.2) :=
      measurable_const.add (((hs.sign.measurable.comp measurable_fst).const_mul δ).mul measurable_snd)
    have hn : Continuous normal := continuous_sin.prodMk continuous_cos
    exact (hp.comp measurable_fst).add ((hs.measurable.comp measurable_fst).smul
      ((hn.measurable.comp ha).sub measurable_const))
  apply hb.half.window
  · exact (hk.measurable.comp measurable_snd).mul (h.measurable_deficit hs.measurable hz)
  obtain ⟨C, hc, hC⟩ := h.deficit_bound hs
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with x hx t
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hk' t)).trans (hx _)

theorem sine (hp : Measurable p) (hs : Observed μ s) (hb : Observed μ β) (θ δ : ℝ) :
    Observed μ (fun x => ((F x).wing (p x) θ (s x) δ (β x)).sine) :=
  h.angular hp hs hb θ δ continuous_sin abs_sin_le_one

theorem cosine (hp : Measurable p) (hs : Observed μ s) (hb : Observed μ β) (θ δ : ℝ) :
    Observed μ (fun x => ((F x).wing (p x) θ (s x) δ (β x)).cosine) :=
  h.angular hp hs hb θ δ continuous_cos abs_cos_le_one

end FieldObservation
end UniqueCFT.Geometry
end
