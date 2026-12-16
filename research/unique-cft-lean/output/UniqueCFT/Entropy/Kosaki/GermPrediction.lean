module

public import UniqueCFT.Entropy.Kosaki.GermRecord
public import UniqueCFT.Entropy.Kosaki.GermRegion

/-! Moving a finite predictor from its original probability law to a
common coupling. Only the tested orthogonality equation is needed:
the explicit formula on a zero-mass record plays no role. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {Z : Ω → Ξ}
    {u v : Lp ℝ 2 μ} {F G : Ξ → ℝ}

theorem inner_of_sample (hZ : MeasurePreserving Z μ ν)
    (hF : Measurable F) (hG : Measurable G)
    (hu : u =ᵐ[μ] fun ω => F (Z ω)) (hv : v =ᵐ[μ] fun ω => G (Z ω)) :
    ⟪u, v⟫ = ∫ σ, F σ * G σ ∂ν := by
  rw [L2.inner_def, ← hZ.map_eq, integral_map (f := fun σ => F σ * G σ)
    hZ.measurable.aemeasurable (hF.mul hG).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hu, hv] with ω h₁ h₂
  rw [h₁, h₂, Real.inner_apply]

theorem dist_sq_of_sample (hZ : MeasurePreserving Z μ ν)
    (hF : Measurable F) (hG : Measurable G)
    (hu : u =ᵐ[μ] fun ω => F (Z ω)) (hv : v =ᵐ[μ] fun ω => G (Z ω)) :
    dist u v ^ 2 = ∫ σ, (F σ - G σ) ^ 2 ∂ν := by
  have he : u - v =ᵐ[μ] fun ω => F (Z ω) - G (Z ω) := by
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with ω h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂]
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_of_sample hZ (hF.sub hG) (hF.sub hG) he he]
  simp only [Pi.sub_apply, sq]

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [IsFiniteMeasure μ]

theorem record_projection_eq_of_pair {z : Ω → A} (hz : Measurable z)
    (f : A → ℝ) (h : ∀ g : A → ℝ, (∫ ω, u ω * g (z ω) ∂μ) =
      ∫ ω, f (z ω) * g (z ω) ∂μ) :
    (recordSpace μ hz).starProjection u = recordMap μ hz f := by
  refine eq_starProjection_of_mem_of_inner_eq_zero ⟨f, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  rw [inner_sub_left, sub_eq_zero]
  have h₁ : ⟪u, recordMap μ hz g⟫ = ∫ ω, u ω * g (z ω) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [recordMap_ae μ hz g] with ω he
    rw [he, Real.inner_apply]
  rw [h₁, h, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [recordMap_ae μ hz g, recordMap_ae μ hz f] with ω hg hf
  rw [hg, hf, Real.inner_apply]

/-- The predictor identity can be checked on the original spin law
before pullback. In particular the sample map need not be injective. -/
theorem record_projection_eq_of_sample (hZ : MeasurePreserving Z μ ν)
    {z : Ξ → A} (hz : Measurable z) (hF : Measurable F)
    (hu : u =ᵐ[μ] fun ω => F (Z ω)) (f : A → ℝ)
    (h : ∀ g : A → ℝ, (∫ σ, f (z σ) * g (z σ) ∂ν) = ∫ σ, F σ * g (z σ) ∂ν) :
    (recordSpace μ (hz.comp hZ.measurable)).starProjection u =
      recordMap μ (hz.comp hZ.measurable) f := by
  let hm := hz.comp hZ.measurable
  refine eq_starProjection_of_mem_of_inner_eq_zero ⟨f, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  have hg := (measurable_of_finite g).comp hz
  have hf := (measurable_of_finite f).comp hz
  rw [inner_sub_left, sub_eq_zero,
    inner_of_sample hZ hF hg hu (recordMap_ae μ hm g),
    inner_of_sample hZ hf hg (recordMap_ae μ hm f) (recordMap_ae μ hm g)]
  exact (h g).symm

end UniqueCFT.Entropy.Kosaki
end
