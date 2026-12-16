module

public import UniqueCFT.Entropy.Contact.SeamDensity
public import Mathlib.MeasureTheory.PiSystem

/-! Equality of conditional expectations tested on two families of
events. The families may jointly generate the record only modulo
ambient null sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set MeasurableSpace

variable {α : Type*} {A B m m₀ : MeasurableSpace α} {μ : Measure α}

/-- Every event in m is read, up to null sets, by the two subrecords. -/
def JointEvents (μ : Measure α) (m A B : MeasurableSpace α) : Prop :=
  ∀ s : Set α, MeasurableSet[m] s → ∃ t, MeasurableSet[A ⊔ B] t ∧ s =ᵐ[μ] t

theorem JointEvents.of_le (h : m ≤ A ⊔ B) : JointEvents μ m A B :=
  fun s hs => ⟨s, h s hs, by rfl⟩

private def rectangles (A B : MeasurableSpace α) : Set (Set α) :=
  {u | ∃ s t, MeasurableSet[A] s ∧ MeasurableSet[B] t ∧ u = s ∩ t}

private theorem pi_rectangles (A B : MeasurableSpace α) : IsPiSystem (rectangles A B) := by
  rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨s', t', hs', ht', rfl⟩ _
  exact ⟨_, _, hs.inter hs', ht.inter ht', inter_inter_inter_comm _ _ _ _⟩

private theorem generate_rectangles (A B : MeasurableSpace α) :
    A ⊔ B = generateFrom (rectangles A B) := by
  refine le_antisymm (sup_le ?_ ?_) (generateFrom_le ?_)
  · intro s hs
    exact measurableSet_generateFrom ⟨s, univ, hs, .univ, (inter_univ s).symm⟩
  · intro t ht
    exact measurableSet_generateFrom ⟨univ, t, .univ, ht, (univ_inter t).symm⟩
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact ((le_sup_left : A ≤ A ⊔ B) _ hs).inter ((le_sup_right : B ≤ A ⊔ B) _ ht)

variable {f g : α → ℝ}

/-- A monotone-class argument only on events, with no kernel or
disintegration hypothesis. -/
theorem JointEvents.integral_eq (h : JointEvents μ m A B) (hA : A ≤ m₀) (hB : B ≤ m₀)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ s t, MeasurableSet[A] s → MeasurableSet[B] t →
      (∫ x in s ∩ t, f x ∂μ) = ∫ x in s ∩ t, g x ∂μ)
    (u : Set α) (hu : MeasurableSet[m] u) :
    (∫ x in u, f x ∂μ) = ∫ x in u, g x ∂μ := by
  obtain ⟨v, hv, huv⟩ := h u hu
  rw [setIntegral_congr_set huv, setIntegral_congr_set (f := g) huv]
  have hle : A ⊔ B ≤ m₀ := sup_le hA hB
  have hall : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    simpa using he univ univ .univ .univ
  clear huv
  induction v, hv using MeasurableSpace.induction_on_inter (generate_rectangles A B)
      (pi_rectangles A B) with
  | empty => simp
  | basic s hs =>
    obtain ⟨u, v, hu, hv, rfl⟩ := hs
    exact he _ _ hu hv
  | compl s hs ih => rw [setIntegral_compl (hle _ hs) hf, setIntegral_compl (hle _ hs) hg, hall, ih]
  | iUnion s hd hs ih =>
    rw [integral_iUnion (fun i => hle _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => hle _ (hs i)) hd hg.integrableOn]
    exact tsum_congr ih

variable [IsFiniteMeasure μ]

theorem JointEvents.cond_eq (h : JointEvents μ m A B) (hm : m ≤ m₀)
    (hA : A ≤ m₀) (hB : B ≤ m₀) (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ s t, MeasurableSet[A] s → MeasurableSet[B] t →
      (∫ x in s ∩ t, f x ∂μ) = ∫ x in s ∩ t, g x ∂μ) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hg
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro u hu _
  rw [setIntegral_condExp hm hf hu]
  exact h.integral_eq hA hB hf hg he _ hu

theorem JointEvents.ae_eq (h : JointEvents μ m A B) (hm : m ≤ m₀)
    (hA : A ≤ m₀) (hB : B ≤ m₀) (hf : RecordBound μ m f) (hg : RecordBound μ m g)
    (he : ∀ s t, MeasurableSet[A] s → MeasurableSet[B] t →
      (∫ x in s ∩ t, f x ∂μ) = ∫ x in s ∩ t, g x ∂μ) :
    f =ᵐ[μ] g :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
    (fun _ _ _ => (hf.integrable hm).integrableOn)
    (fun _ _ _ => (hg.integrable hm).integrableOn)
    (fun s hs _ => h.integral_eq hA hB (hf.integrable hm) (hg.integrable hm) he s hs)
    hf.measurable hg.measurable

end UniqueCFT.Entropy.Planar
end
