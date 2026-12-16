module

public import UniqueCFT.Conformal.Probe.Change

/-! Remove the two cutoffs in the correct order: choose a separated
region with small tails, then a test width, then the microscopic mesh.
The kernel and the exterior probability space can change at each step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Filter Set Topology

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Fintype I]
  {B : ι → Type*} [∀ i, MeasurableSpace (B i)]
  {l : Filter ι} {ρ : ∀ i, Measure (B i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {μ : Measure X} [IsAddHaarMeasure μ] {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {h : ι → ℝ} {e : I → X} {v : ℝ → X → I → ℝ} {α : X → ℝ → X}
  {f : ∀ i, B i → X → ℝ} {J D : ℝ}

/-- Local hypotheses after removing a neighborhood of collisions and
the boundary. The two sets G and L refer to the original and transformed
position spaces respectively. -/
def InteriorEstimate (l : Filter ι) (ρ : ∀ i, Measure (B i))
    (μ : Measure X) (U : Set X) (h : ι → ℝ) (e : I → X)
    (v : ℝ → X → I → ℝ) (α : X → ℝ → X) (f : ∀ i, B i → X → ℝ) (J D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G L : Set X) (r C : ℝ),
    MeasurableSet G ∧ G ⊆ U ∧ 0 < r ∧ 0 ≤ C ∧ Motion μ G L α r J ∧
    ∀ᶠ i in l,
      (∫ y in (Set.univ ×ˢ G)ᶜ, displacement (f i) α y ^ 2 ∂(ρ i).prod (μ.restrict U)) ≤ ε ∧
      (∀ᵐ y ∂(ρ i).prod (μ.restrict G), Interior μ e v (f i y.1) (α y.2) C r (h i)) ∧
      Budget (ρ i) (μ.restrict L) (h i) e v (f i) D

omit [∀ i, IsProbabilityMeasure (ρ i)] in
theorem InteriorEstimate.tests (hest : InteriorEstimate l ρ μ U h e v α f J D)
    (hp : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0)) (he : ∀ i, ‖e i‖ ≤ 1)
    (mv : ∀ i, Measurable fun z : ℝ × X => v z.1 z.2 i)
    (mf : ∀ᶠ i in l, Measurable fun z : B i × X => f i z.1 z.2)
    [∀ i, IsFiniteMeasure (ρ i)] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ ν : Measure (ℝ × X), IsProbabilityMeasure ν ∧
      Tested ((ρ i).prod (μ.restrict U)) ν (displacement (f i) α) (J * D) ε := by
  obtain ⟨G, L, r, C, hG, hGU, hr, hC, hm, hu⟩ := hest ε hε
  obtain ⟨ν, hν, d, hd, ht⟩ := hm.test hG hGU hC hr hε e he mv
  filter_upwards [hp, hh.eventually (gt_mem_nhds hd), mf, hu] with i hi hhi hfi hgi
  exact ⟨ν, hν, ht _ hi hhi.le _ _ hfi hgi.1 hgi.2.1 hgi.2.2⟩

/-- The sharp squared endpoint estimate. The norm bound on the
individual endpoints may depend on the mesh. -/
theorem InteriorEstimate.endpoint (hest : InteriorEstimate l ρ μ U h e v α f J D)
    (hp : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0)) (he : ∀ i, ‖e i‖ ≤ 1)
    (mv : ∀ i, Measurable fun z : ℝ × X => v z.1 z.2 i)
    (mf : ∀ᶠ i in l, Measurable fun z : B i × X => f i z.1 z.2)
    (hmi : ∀ᶠ i in l, MemLp (displacement (f i) α) 2 ((ρ i).prod (μ.restrict U)))
    (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (c : ℝ) (hc : J * D < c) :
    ∀ᶠ i in l, (∫ z, displacement (f i) α z ^ 2 ∂(ρ i).prod (μ.restrict U)) ≤ c := by
  have hvol : ∀ᶠ i in l, ((ρ i).prod (μ.restrict U)).real univ ≤ μ.real U := by
    refine Eventually.of_forall fun i => ?_
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
      one_mul, Measure.restrict_apply_univ]
    exact le_rfl
  exact eventually_sq_le_of_tests (mul_nonneg hJ hD) ENNReal.toReal_nonneg hvol hmi
    (hest.tests hp hh he mv mf) c hc

end UniqueCFT.Probe
end
