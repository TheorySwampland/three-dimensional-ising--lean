module

public import UniqueCFT.Entropy.Planar.Correction
public import UniqueCFT.Entropy.Contact.SeamReference

/-!
# Transport of conditional expectations

A measure-preserving equivalence matching two subrecords in both
directions intertwines their conditional expectations. We use equality
of set integrals and keep the original ambient measure throughout.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {r r' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {φ : α ≃ᵐ α}

theorem RecordBound.pull {q : α → ℝ} (hq : RecordBound μ r q)
    (hφ : MeasurePreserving φ μ μ) (hr : Measurable[r',r] φ) :
    RecordBound μ r' (q ∘ φ) := by
  obtain ⟨C, hC⟩ := hq.bound
  refine ⟨⟨hq.measurable.mk q ∘ φ, hq.measurable.stronglyMeasurable_mk.comp_measurable hr,
    hφ.quasiMeasurePreserving.ae_eq_comp hq.measurable.ae_eq_mk⟩,
    C, hφ.quasiMeasurePreserving.ae hC⟩

theorem setIntegral_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hφ : MeasurePreserving φ μ μ) (f : α → E) (s : Set α) :
    (∫ x in s, (f ∘ φ) x ∂μ) = ∫ x in φ.symm ⁻¹' s, f x ∂μ := by
  have h := hφ.setIntegral_preimage_emb φ.measurableEmbedding f (φ.symm ⁻¹' s)
  rwa [show φ ⁻¹' (φ.symm ⁻¹' s) = s by ext; simp] at h

variable [IsFiniteMeasure μ]

theorem condExp_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hφ : MeasurePreserving φ μ μ) (hr : r ≤ m₀) (hr' : r' ≤ m₀)
    (hR : Measurable[r',r] φ) (hR' : Measurable[r,r'] φ.symm)
    {f : α → E} (hf : Integrable f μ) :
    μ[f | r] ∘ φ =ᵐ[μ] μ[f ∘ φ | r'] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hr' (hφ.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hφ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    _ (stronglyMeasurable_condExp.comp_measurable hR).aestronglyMeasurable
  intro s hs _
  rw [setIntegral_pull hφ, setIntegral_pull hφ, setIntegral_condExp hr hf (hR' hs)]

variable {v n : MeasurableSpace α} {q : α → ℝ}

theorem Reference.intersection (h : Reference μ v n r q)
    (hv : v ≤ m₀) (hn : n ≤ m₀) (hq : RecordBound μ m₀ q)
    {s t : Set α} (hs : MeasurableSet[v] s) (ht : MeasurableSet[n] t) :
    (∫ x in s ∩ t, q x ∂μ) = ∫ x in t, μ[s.indicator (fun _ => (1 : ℝ)) | r] x ∂μ := by
  have h₁ : RecordBound μ v (fun _ => 1) :=
    ⟨aestronglyMeasurable_const, 1, Eventually.of_forall fun _ => abs_one.le⟩
  simpa only [Pi.mul_apply, one_mul, inter_comm t] using h.rect hv hn hq h₁ ht hs

end UniqueCFT.Entropy.Planar

end
