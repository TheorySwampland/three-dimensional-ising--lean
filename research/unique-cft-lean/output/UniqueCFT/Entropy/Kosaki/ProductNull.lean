module

public import UniqueCFT.Entropy.Kosaki.ProductMeasure
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.Real

/-! The diagonal sampling law and the law of two independent samples
have the same null events on the product of two separated local
sigma-algebras. Bounds are imposed only on pairs of measurable events. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set MeasureTheory
open scoped ENNReal

variable {Ω Ξ : Type*} {M L : MeasurableSpace Ω} {N : MeasurableSpace Ξ}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]

theorem measure_le_on_rectangles {μ ν : Measure (Ω × Ξ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : M ≤ mΩ) (hn : N ≤ mΞ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ s t, MeasurableSet[M] s → MeasurableSet[N] t →
      μ.real (s ×ˢ t) ≤ C * ν.real (s ×ˢ t))
    {S : Set (Ω × Ξ)} (hs : MeasurableSet[M.prod N] S) :
    μ S ≤ ENNReal.ofReal C * ν S := by
  have hp : M.prod N ≤ mΩ.prod mΞ :=
    sup_le_sup (MeasurableSpace.comap_mono hm) (MeasurableSpace.comap_mono hn)
  let τ := ENNReal.ofReal C • ν
  have : IsFiniteMeasure τ := ν.smul_finite ENNReal.ofReal_ne_top
  have he : μ.trim hp ≤ τ.trim hp := by
    refine @measure_le_of_rectangles Ω Ξ M N _ _ _ _ ?_
    intro s t hs' ht'
    rw [trim_measurableSet_eq hp (hs'.prod ht'), trim_measurableSet_eq hp (hs'.prod ht')]
    have hb := ENNReal.ofReal_le_ofReal (h s t hs' ht')
    rw [ENNReal.ofReal_mul hc, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hb
    exact hb
  have hh := Measure.le_iff.mp he S hs
  rw [trim_measurableSet_eq hp hs, trim_measurableSet_eq hp hs] at hh
  exact hh

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Only the joint null sets of the two local observations matter. -/
def EquivalentPair (μ : Measure Ω) (M L : MeasurableSpace Ω) : Prop :=
  ∀ S : Set (Ω × Ω), MeasurableSet[M.prod L] S →
    ((@Measure.prod Ω Ω mΩ mΩ μ μ) S = 0 ↔ μ ((fun ω => (ω, ω)) ⁻¹' S) = 0)

theorem equivalentPair_of_odds (hm : M ≤ mΩ) (hl : L ≤ mΩ)
    {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ s t, MeasurableSet[M] s → MeasurableSet[L] t →
      μ.real s * μ.real t ≤ C * μ.real (s ∩ t) ∧
      μ.real (s ∩ t) ≤ C * (μ.real s * μ.real t)) :
    EquivalentPair μ M L := by
  let z (ω : Ω) := (ω, ω)
  have hz : Measurable z := measurable_id.prodMk measurable_id
  let τ := μ.map z
  have hx (s t : Set Ω) (hs : MeasurableSet[M] s) (ht : MeasurableSet[L] t) :
      (μ.prod μ).real (s ×ˢ t) ≤ C * τ.real (s ×ˢ t) ∧
      τ.real (s ×ˢ t) ≤ C * (μ.prod μ).real (s ×ˢ t) := by
    unfold τ
    rw [measureReal_prod_prod, map_measureReal_apply hz ((hm s hs).prod (hl t ht))]
    exact h s t hs ht
  intro S hs
  have hp : M.prod L ≤ mΩ.prod mΩ :=
    sup_le_sup (MeasurableSpace.comap_mono hm) (MeasurableSpace.comap_mono hl)
  have hw : τ S = μ (z ⁻¹' S) := Measure.map_apply hz (hp S hs)
  rw [← hw]
  have h₁ := measure_le_on_rectangles (μ := μ.prod μ) (ν := τ) hm hl (zero_le_one.trans hc)
    (fun s t hu hv => (hx s t hu hv).1) hs
  have h₂ := measure_le_on_rectangles (μ := τ) (ν := μ.prod μ) hm hl (zero_le_one.trans hc)
    (fun s t hu hv => (hx s t hu hv).2) hs
  exact ⟨fun h0 => nonpos_iff_eq_zero.mp (by simpa only [h0, mul_zero] using h₂),
    fun h0 => nonpos_iff_eq_zero.mp (by simpa only [h0, mul_zero] using h₁)⟩

end UniqueCFT.Entropy.Kosaki
end
