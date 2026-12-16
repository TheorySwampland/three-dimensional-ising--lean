module

public import UniqueCFT.Conformal.VariationScale

/-! For scale-covariant laws it is enough to estimate the symmetric
variation inside one fixed test window around the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {Δ r R : ℝ} {μ : FieldLaw} {f : RealTest}

/-- Quotients transform by one power of the dilation parameter. -/
theorem eventually_cosineVariation_normalizedDilation (hs : IsScaleCovariant μ Δ)
    (hr : 0 < r) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), cosineVariation Δ μ f (t / r) =
      r * cosineVariation Δ μ (normalizedDilation Δ r hr f) t := by
  have hp := eventually_timePullback_normalizedDilation Δ hr hf
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  filter_upwards [hp, hn.eventually hp] with t ht ht'
  rw [cosineVariation, cosineVariation, ht, ht', fieldCosine_normalizedDilation hs,
    fieldCosine_normalizedDilation hs, neg_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A vanishing sequence for one test, without uniformity in that test. -/
abbrev VanishingCosineVariationAt (Δ : ℝ) (μ : FieldLaw) (f : RealTest) : Prop :=
  ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun i => cosineVariation Δ μ f (t i)) atTop (𝓝 0)

theorem VanishingCosineVariationAt.of_normalizedDilation (hs : IsScaleCovariant μ Δ)
    (hr : 0 < r) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (h : VanishingCosineVariationAt Δ μ (normalizedDilation Δ r hr f)) :
    VanishingCosineVariationAt Δ μ f := by
  obtain ⟨t, ht, ht₀, ht'⟩ := h
  refine ⟨fun i => t i / r, fun i => div_pos (ht i) hr, by simpa using ht₀.div_const r, ?_⟩
  have hu := ht'.const_mul r
  rw [mul_zero] at hu
  exact hu.congr' (ht₀.eventually (eventually_cosineVariation_normalizedDilation hs hr hf)
    |>.mono fun _ he => he.symm)

theorem vanishingCosineVariation_of_nhds (hs : IsScaleCovariant μ Δ)
    {U : Set (Point 2)} (hU : U ∈ 𝓝 (0 : Point 2))
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      tsupport (f : Point 2 → ℝ) ⊆ U → VanishingCosineVariationAt Δ μ f) :
    VanishingCosineVariation Δ μ := by
  intro f hf
  obtain ⟨r, hr, hu⟩ := exists_normalizedDilation_subset Δ hf hU
  exact VanishingCosineVariationAt.of_normalizedDilation hs hr hf
    (h _ (compact_normalizedDilation Δ hr hf) hu)

/-- Reduction to a metric ball of any positive radius. -/
theorem vanishingCosineVariation_of_ball (hs : IsScaleCovariant μ Δ) (hR : 0 < R)
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      tsupport (f : Point 2 → ℝ) ⊆ Metric.ball (0 : Point 2) R →
      VanishingCosineVariationAt Δ μ f) :
    VanishingCosineVariation Δ μ :=
  vanishingCosineVariation_of_nhds hs (Metric.ball_mem_nhds _ hR) h

/-- Reduction to a Euclidean ball, in particular the radius 1/8 used
by the local observation argument. -/
theorem vanishingCosineVariation_of_sqLength (hs : IsScaleCovariant μ Δ) (hR : 0 < R)
    (h : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < R ^ 2) →
      VanishingCosineVariationAt Δ μ f) :
    VanishingCosineVariation Δ μ := by
  have hc : Continuous sqLength := by unfold sqLength dotProduct; fun_prop
  have h0 : sqLength 0 < R ^ 2 := by simpa [sqLength] using sq_pos_of_pos hR
  exact vanishingCosineVariation_of_nhds hs
    (U := {y | sqLength y < R ^ 2}) ((hc.tendsto 0).eventually (gt_mem_nhds h0))
    fun f hf hu => h f hf fun _ hy => hu hy

end UniqueCFT
end
