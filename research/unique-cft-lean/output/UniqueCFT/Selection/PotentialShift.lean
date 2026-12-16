module

public import UniqueCFT.Selection.PotentialPoincare
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Translate a trimmed square in the second radius label. This lets a
diagonal time increment be read as a horizontal increment followed by a
vertical one, both based at the same interior point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Domain of diagonal increments that stay in the square. -/
def lowerSquare (a b h : ℝ) : Set (ℝ × ℝ) := Icc a (b - h) ×ˢ Icc a (b - h)

/-- Centers with room for a positive horizontal and negative vertical step. -/
def upperSquare (a b h : ℝ) : Set (ℝ × ℝ) := Icc a (b - h) ×ˢ Icc (a + h) b

/-- Translate the second radius label down by one step. -/
def shiftLabel (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 - h)

/-- Pull a diagonal difference quotient back to the trimmed centers
and extend it by zero elsewhere. -/
def shiftedSquare (a b h : ℝ) (E : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (upperSquare a b h).indicator (E ∘ shiftLabel h)

variable {a b h : ℝ} {E : ℝ × ℝ → ℝ}

theorem lowerSquare.measurable (a b h : ℝ) : MeasurableSet (lowerSquare a b h) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem upperSquare.measurable (a b h : ℝ) : MeasurableSet (upperSquare a b h) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem uniformLabel.interior (a b : ℝ) : ∀ᵐ x ∂uniformLabel a b, x ∈ Ioo a b := by
  rw [uniformLabel.ae_iff, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem labelSquare.interior (a b : ℝ) :
    ∀ᵐ z ∂labelSquare a b, z.1 ∈ Ioo a b ∧ z.2 ∈ Ioo a b :=
  (Measure.quasiMeasurePreserving_fst.ae (uniformLabel.interior a b)).and
    (Measure.quasiMeasurePreserving_snd.ae (uniformLabel.interior a b))

/-- Both trimmed domains exhaust the square up to its null boundary. -/
theorem labelSquare.trim (a b : ℝ) : ∀ᵐ z ∂labelSquare a b,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), z ∈ lowerSquare a b h ∧ z ∈ upperSquare a b h := by
  filter_upwards [labelSquare.interior a b] with z hz
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr hz.1.2)),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hz.2.2)),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hz.2.1))]
    with h hx hy hy'
  have hu : z.1 ∈ Icc a (b - h) := ⟨hz.1.1.le, by linarith only [hx]⟩
  exact ⟨⟨hu, hz.2.1.le, by linarith only [hy]⟩,
    ⟨hu, by linarith only [hy'], hz.2.2.le⟩⟩

private theorem uniformLabel.shift (a b : ℝ) (hh : 0 ≤ h) :
    MeasurePreserving (fun y => y + -h)
      ((uniformLabel a b).restrict (Icc (a + h) b))
      ((uniformLabel a b).restrict (Icc a (b - h))) := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (-h)).restrict_preimage
    (measurableSet_Icc (a := a) (b := b - h))
  have hpre : (fun y => y + -h) ⁻¹' Icc a (b - h) = Icc (a + h) b := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hpre] at hp
  unfold uniformLabel
  rw [Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset (Icc_subset_Icc (le_add_of_nonneg_right hh) le_rfl),
    Measure.restrict_restrict_of_subset (Icc_subset_Icc le_rfl (sub_le_self b hh))]
  refine ⟨hp.measurable, ?_⟩
  rw [Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]

/-- Translation preserves the normalization inherited from the whole square. -/
theorem shiftLabel.preserving (hab : a < b) (hh : 0 ≤ h) :
    MeasurePreserving (shiftLabel h)
      ((labelSquare a b).restrict (upperSquare a b h))
      ((labelSquare a b).restrict (lowerSquare a b h)) := by
  have := uniformLabel.probability hab
  unfold upperSquare lowerSquare labelSquare
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  exact (MeasurePreserving.id _).prod (uniformLabel.shift a b hh)

theorem shiftedSquare.integrable (hab : a < b) (hh : 0 ≤ h) (he : Integrable E (labelSquare a b)) :
    Integrable (shiftedSquare a b h E) (labelSquare a b) :=
  IntegrableOn.integrable_indicator
    ((shiftLabel.preserving hab hh).integrable_comp_of_integrable he.restrict)
    (upperSquare.measurable _ _ _)

theorem shiftedSquare.integral (hab : a < b) (hh : 0 ≤ h) (E : ℝ × ℝ → ℝ) :
    (∫ z, shiftedSquare a b h E z ∂labelSquare a b) =
      ∫ z in lowerSquare a b h, E z ∂labelSquare a b := by
  rw [shiftedSquare, integral_indicator (upperSquare.measurable _ _ _)]
  exact (shiftLabel.preserving hab hh).integral_comp
    (MeasurableEmbedding.id.prodMap (MeasurableEquiv.addRight (-h)).measurableEmbedding) E

end UniqueCFT.Selection
end
