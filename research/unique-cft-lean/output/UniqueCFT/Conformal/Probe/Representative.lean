module

public import UniqueCFT.Conformal.Probe.Endpoint

/-! Changes of the finite sampler on a null set have no effect on the
joint exterior and position estimates, including arbitrary tail cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Overlap

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Ω]
  {μ : Measure X} [SigmaFinite μ] {ξ η : Ω → X → ℝ}

theorem kernel_congr (h : ∀ σ, ξ σ =ᵐ[μ] η σ) (p : Y → Ω → ℝ)
    (ρ : Measure Y) (n : ℕ) :
    (fun z => kernel p ξ n z.1 z.2) =ᵐ[ρ.prod (locations μ n)]
      (fun z => kernel p η n z.1 z.2) := by
  have he : ∀ᵐ x ∂locations μ n, ∀ σ, ∀ j, ξ σ (x j) = η σ (x j) :=
    ae_all_iff.mpr fun σ => ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)).eventually (h σ)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with z hz
  unfold kernel weightedMoment
  exact Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => hz σ i))

theorem setIntegral_kernel_sq_congr (h : ∀ σ, ξ σ =ᵐ[μ] η σ)
    (p : Y → Ω → ℝ) (ρ : Measure Y) (n : ℕ) (S : Set (Y × (Fin n → X))) :
    (∫ z in S, kernel p ξ n z.1 z.2 ^ 2 ∂ρ.prod (locations μ n)) =
      ∫ z in S, kernel p η n z.1 z.2 ^ 2 ∂ρ.prod (locations μ n) :=
  integral_congr_ae (ae_restrict_of_ae ((kernel_congr h p ρ n).fun_comp (fun z => z ^ 2)))

end UniqueCFT.Probe
end
