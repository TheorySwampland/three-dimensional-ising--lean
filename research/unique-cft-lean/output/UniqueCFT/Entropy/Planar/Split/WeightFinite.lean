module

public import UniqueCFT.Entropy.Planar.Split.WeightCell

/-!
# Simultaneous balancing for a finite family of inner events

Refine the current cell by one additional event and glue the two
corrections. Neither the lower nor the upper bound changes on refinement.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open MeasureTheory Filter Set
open scoped Classical

variable {α : Type*} {E F Z m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {q v w : α → ℝ} {l r : ℝ} {s t : Set α}

theorem Admissible.piece (hv : Admissible μ m l r v) (hw : Admissible μ m l r w)
    (ht : MeasurableSet[m] t) (hr : 0 < r) :
    Admissible μ m l r (t.piecewise v w) := by
  have he : t.piecewise v w = t.indicator v + tᶜ.indicator w := by
    funext x
    by_cases h : x ∈ t <;> simp [h]
  constructor
  · rw [he]
    exact ((hv.record hr).indicator ht).measurable.add
      ((hw.record hr).indicator ht.compl).measurable
  filter_upwards [hv.interval, hw.interval] with x hx hy
  by_cases h : x ∈ t
  · simpa [h] using hx
  simpa [h] using hy

abbrev Event (E : MeasurableSpace α) := {s : Set α // MeasurableSet[E] s}

variable [IsProbabilityMeasure μ]

theorem CellLaw.join (p : CellLaw μ E F Z q l r) (hs : MeasurableSet[E] s)
    (ht : MeasurableSet[E] t)
    (hv : Admissible μ (E ⊔ F) l r v) (hw : Admissible μ (E ⊔ F) l r w)
    (h₁ : Balanced μ Z q v (s ∩ t)) (h₂ : Balanced μ Z q w (s \ t)) :
    Balanced μ Z q (t.piecewise v w) s := by
  intro a ha
  have hm₁ := p.left _ (hs.inter ht)
  have hm₂ := p.left _ (hs.diff ht)
  have hi (f) (hf : Admissible μ (E ⊔ F) l r f) : Integrable (f * q) μ :=
    (((hf.record p.upper).mono p.join_le).mul p.weight).integrable le_rfl
  have he : s.indicator (t.piecewise v w * q) =
      (s ∩ t).indicator (v*q) + (s \ t).indicator (w*q) := by
    funext x
    by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h,h']
  change (∫ x in a ∩ s, (t.piecewise v w * q) x ∂μ) = _
  rw [← setIntegral_indicator (p.left _ hs), he, integral_add'
      ((hi v hv).indicator hm₁).integrableOn ((hi w hw).indicator hm₂).integrableOn,
      setIntegral_indicator hm₁, setIntegral_indicator hm₂]
  exact ((congrArg₂ (· + ·) (h₁ a ha) (h₂ a ha))).trans
    (by rw [← add_mul, measureReal_inter_add_sdiff (p.left _ ht)])

theorem CellLaw.finite_on (p : CellLaw μ E F Z q l r) (I : Finset (Event E))
    (s : Set α) (hs : MeasurableSet[E] s) :
    ∃ w, Admissible μ (E ⊔ F) l r w ∧ Balanced μ Z q w s ∧
      ∀ t ∈ I, Balanced μ Z q w (s ∩ t.val) := by
  induction I using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨w,hw,h⟩ := p.single hs
    exact ⟨w,hw,h,by simp⟩
  | @insert t I _ ih =>
    obtain ⟨v,hv,h₁,hv'⟩ := ih _ (hs.inter t.prop)
    obtain ⟨w,hw,h₂,hw'⟩ := ih _ (hs.diff t.prop)
    refine ⟨t.val.piecewise v w, hv.piece hw ((le_sup_left : E ≤ E ⊔ F) _ t.prop) p.upper,
      p.join hs t.prop hv hw h₁ h₂,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · intro a ha
      refine Eq.trans (setIntegral_congr_fun ((p.right _ ha).inter (p.left _ (hs.inter u.prop)))
        (g := fun x => v x * q x) ?_) (h₁ _ ha)
      exact fun x hx => by simp [hx.2.2]
    refine p.join (hs.inter u.prop) t.prop hv hw ?_ ?_
    · rw [inter_right_comm]
      exact hv' _ hu
    rw [show (s ∩ u.val) \ t.val = (s \ t.val) ∩ u.val by ext; simp; tauto]
    exact hw' _ hu

theorem CellLaw.finite (p : CellLaw μ E F Z q l r) (I : Finset (Event E)) :
    ∃ w, Admissible μ (E ⊔ F) l r w ∧ ∀ t ∈ I, Balanced μ Z q w t.val := by
  obtain ⟨w,hw,_,h⟩ := p.finite_on I univ .univ
  exact ⟨w,hw,fun t ht => by simpa only [univ_inter] using h t ht⟩

end UniqueCFT.Entropy.Planar.SplitWeight
end
