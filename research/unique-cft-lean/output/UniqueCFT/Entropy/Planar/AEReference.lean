module

public import UniqueCFT.Entropy.Planar.AETransport
public import UniqueCFT.Entropy.Planar.RecordMap
public import UniqueCFT.Entropy.Planar.Nested.Events

/-! Transport of the reference law through completed local records.
An event may have a different representative in the target record.
The proofs of conditional expectation and of reference uniqueness
therefore compare the integrals on sets equal almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v v' n n' r r' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {φ : α ≃ᵐ α} {q q' : α → ℝ}

theorem condExp_pull_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hφ : MeasurePreserving φ μ μ) (hr : r ≤ m₀) (hr' : r' ≤ m₀)
    (hR : Adapted μ r' r φ) (hR' : Adapted μ r r' φ.symm)
    {f : α → E} (hf : Integrable f μ) :
    μ[f | r] ∘ φ =ᵐ[μ] μ[f ∘ φ | r'] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hr' (hφ.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hφ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    _ (hR.pull hφ stronglyMeasurable_condExp.aestronglyMeasurable)
  intro s hs _
  obtain ⟨t,ht,he⟩ := hR' s hs
  rw [setIntegral_pull hφ, setIntegral_pull hφ, setIntegral_congr_set he,
    setIntegral_congr_set (f := f) he, setIntegral_condExp hr hf ht]

variable [Fact (m ≤ m₀)]

theorem reference_map_ae (hφ : MeasurePreserving φ μ μ) (hm : Adapted μ m m φ)
    (hv : v ≤ m) (hv' : v' ≤ m) (hr : r ≤ n) (hr' : r' ≤ n')
    (hV : Adapted μ v v' φ.symm) (hN : Adapted μ n n' φ.symm)
    (hR : Adapted μ r' r φ) (hR' : Adapted μ r r' φ.symm)
    (h : Correction m n μ q) (h' : Correction m n' μ q')
    (hjoin : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v' ⊔ n') 2 μ)
    (href : Reference μ v n r q) (href' : Reference μ v' n' r' q') :
    q ∘ φ =ᵐ[μ] q' := by
  have h₀ := (Fact.out : m ≤ m₀)
  have hn := h.sub.trans h₀
  have hn' := h'.sub.trans h₀
  refine (JointEvents.of_lpMeas hjoin h₀).ae_eq h₀ (hv'.trans h₀) hn'
    (h.record.pull_ae hφ hm) h'.record ?_
  intro s t hs ht
  obtain ⟨A,hA,hA'⟩ := hV s hs
  obtain ⟨B,hB,hB'⟩ := hN t ht
  let F := A.indicator fun _ => (1 : ℝ)
  have hF : Integrable F μ :=
    (RecordBound.indicator_one hA).integrable (hv.trans h₀)
  have he : F ∘ φ =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hφ.quasiMeasurePreserving.ae hA'] with x hx
    have ha : x ∈ s ↔ φ x ∈ A := by
      simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using
        (show φ x ∈ φ.symm ⁻¹' s ↔ φ x ∈ A from hx)
    change A.indicator (fun _ => (1 : ℝ)) (φ x) = _
    by_cases hsx : x ∈ s
    · rw [Set.indicator_of_mem (ha.mp hsx), Set.indicator_of_mem hsx]
    rw [Set.indicator_of_notMem (mt ha.mpr hsx), Set.indicator_of_notMem hsx]
  have hc := (condExp_pull_ae hφ (hr.trans hn) (hr'.trans hn') hR hR' hF).trans
    (condExp_congr_ae he)
  calc
    _ = ∫ x in φ.symm ⁻¹' (s ∩ t), q x ∂μ := setIntegral_pull hφ q (s ∩ t)
    _ = ∫ x in A ∩ B, q x ∂μ := setIntegral_congr_set (ae_eq_set_inter hA' hB')
    _ = ∫ x in B, μ[F | r] x ∂μ :=
      href.intersection (hv.trans h₀) hn (h.record.mono h₀) hA hB
    _ = ∫ x in φ.symm ⁻¹' t, μ[F | r] x ∂μ := setIntegral_congr_set hB'.symm
    _ = ∫ x in t, (μ[F | r] ∘ φ) x ∂μ := (setIntegral_pull hφ _ t).symm
    _ = ∫ x in t, μ[s.indicator (fun _ => (1 : ℝ)) | r'] x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hc)
    _ = _ := (href'.intersection (hv'.trans h₀) hn' (h'.record.mono h₀) hs ht).symm

end UniqueCFT.Entropy.Planar
end
