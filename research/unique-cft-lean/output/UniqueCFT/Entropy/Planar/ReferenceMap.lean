module

public import UniqueCFT.Entropy.Planar.RecordMap
public import UniqueCFT.Entropy.Planar.Nested.Events

/-!
# Transport and uniqueness of the reference density

The reference condition determines integrals of q over all intersections
of window and exterior events. These events generate the full plane record
modulo null sets. It follows that transporting the three records also
transports the correction, with no choice of a conditional density version.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v v' n n' r r' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {φ : α ≃ᵐ α} {q q' : α → ℝ}

/-- Transport of corrections requires only the two ring maps and the
inverse maps on the window and exterior records. -/
theorem reference_map (hφ : MeasurePreserving φ μ μ) (hm : Measurable[m,m] φ)
    (hv : v ≤ m) (hv' : v' ≤ m) (hr : r ≤ n) (hr' : r' ≤ n')
    (hV : Measurable[v,v'] φ.symm) (hN : Measurable[n,n'] φ.symm)
    (hR : Measurable[r',r] φ) (hR' : Measurable[r,r'] φ.symm)
    (h : Correction m n μ q) (h' : Correction m n' μ q')
    (hjoin : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v' ⊔ n') 2 μ)
    (href : Reference μ v n r q) (href' : Reference μ v' n' r' q') :
    q ∘ φ =ᵐ[μ] q' := by
  have h₀ := (Fact.out : m ≤ m₀)
  have hn := h.sub.trans h₀
  have hn' := h'.sub.trans h₀
  refine (JointEvents.of_lpMeas hjoin h₀).ae_eq h₀ (hv'.trans h₀) hn'
    (h.record.pull hφ hm) h'.record ?_
  intro s t hs ht
  let A := φ.symm ⁻¹' s
  let B := φ.symm ⁻¹' t
  have hA : MeasurableSet[v] A := hV hs
  have hB : MeasurableSet[n] B := hN ht
  let F := A.indicator fun _ => (1 : ℝ)
  have hF : Integrable F μ :=
    (RecordBound.indicator_one hA).integrable (hv.trans h₀)
  have he : F ∘ φ = s.indicator (fun _ => (1 : ℝ)) := by
    funext x
    have hx : φ x ∈ A ↔ x ∈ s := by
      change φ.symm (φ x) ∈ s ↔ x ∈ s
      rw [φ.symm_apply_apply]
    change A.indicator (fun _ => (1 : ℝ)) (φ x) = _
    by_cases hsx : x ∈ s
    · rw [Set.indicator_of_mem (hx.mpr hsx), Set.indicator_of_mem hsx]
    · rw [Set.indicator_of_notMem (mt hx.mp hsx), Set.indicator_of_notMem hsx]
  have hc := condExp_pull hφ (hr.trans hn) (hr'.trans hn') hR hR' hF
  rw [he] at hc
  calc
    _ = ∫ x in A ∩ B, q x ∂μ := setIntegral_pull hφ q (s ∩ t)
    _ = ∫ x in B, μ[F | r] x ∂μ :=
      href.intersection (hv.trans h₀) hn (h.record.mono h₀) hA hB
    _ = ∫ x in t, (μ[F | r] ∘ φ) x ∂μ := (setIntegral_pull hφ _ t).symm
    _ = ∫ x in t, μ[s.indicator (fun _ => (1 : ℝ)) | r'] x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hc)
    _ = _ := (href'.intersection (hv'.trans h₀) hn' (h'.record.mono h₀) hs ht).symm

end UniqueCFT.Entropy.Planar

end
