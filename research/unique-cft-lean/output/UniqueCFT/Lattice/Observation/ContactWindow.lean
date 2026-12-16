module

public import UniqueCFT.Lattice.Observation.FourthWindow
public import UniqueCFT.Lattice.Observation.Contact

/-!
The terminal hit estimate without compensation. On the restored side the
volume expectation is the sum of the single-site hit probabilities divided
by the contact scale. The fourth moment is supplied by the embedded window.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

open Contact Overlap

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : RandomCurrent.Graph V L) {H : B → V → ℝ} (mH : ∀ i, Measurable fun b => H b i)
    (x : V) (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {v c C K p : ℝ}

/-- Hit probability with the common field updated from the local data. -/
def meanHit (μ : Measure (B × E)) (H : B → V → ℝ) (w : ι → E) (J : Finset V) : ℝ :=
  ∫ z, opposite (coupling G) (updated H r w z) x (hit G x J) ∂μ

include hw mH in
omit [FiniteDimensional ℝ E] in
theorem integral_opposite_volume (μ : Measure (B × E)) [IsFiniteMeasure μ]
    (I : Finset V) (v : ℝ) :
    (∫ z, opposite (coupling G) (updated H r w z) x (volume G x I v) ∂μ) =
      (∑ i ∈ I, meanHit G x r μ H w {i}) / v := by
  let A := pinnedExperiment (coupling G) x r w H mH
  have hi (i : V) (_ : i ∈ I) :
      Integrable (fun z => opposite (coupling G) (updated H r w z) x (hit G x {i})) μ := by
    have hj : Integrable (A.full (hit G x {i})) μ := by
      refine Integrable.of_bound (A.measurable_full _).aestronglyMeasurable 1 ?_
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (A.full_nonneg _ (hit_nonneg _ _ _) z)]
      exact A.full_le_one _ (hit_le_one _ _ _) z
    exact hj.congr (Eventually.of_forall fun z => pinned_full _ _ mH _ hw _ z)
  simp only [opposite_volume, integral_div, integral_finsetSum I hi, meanHit]

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {g : B × E → ℝ}
  {ν : CriticalState} {d b s : ℕ} {K₀ : ℝ} {T : Finset Site} {o : ↥T} {e : ↥T ↪ V}

include hw in
/-- The contact estimate for a receiver in an ordinary embedded window.
No terminal probability lower bound is needed. The remaining geometric
input compares a hit with the cluster volume in the erased system. -/
theorem hit_le_window (h4 : WindowFourth ν d b K₀) (hs : 0 < s)
    (hwindow : WindowEmbedding (coupling G) e o (b * s))
    (J : Finset V) (I : Finset ↥T) (hI : ∀ i ∈ I, latticeRadius (i.val - o.val) ≤ d * s)
    (hx : ∀ i, latticeRadius (i.val - o.val) < b * s → e i ≠ x)
    (hH : ∀ᵐ u ∂ρ, ∀ i, latticeRadius (i.val - o.val) < b * s → H u (e i) = 0)
    (hC : 1 ≤ C) (he : (pinnedExperiment (coupling G) x r w H mH).Estimates ρ g p K)
    (hh : ∀ᵐ u ∂ρ, opposite (coupling G) (H u) x (hit G x J) ≤
      C * opposite (coupling G) (H u) x (volume G x (I.map e) (volumeScale ν s))) :
    let μ := densityMeasure (ρ.prod (stdGaussian E)) g
    let M := max K K₀
    meanHit G x r μ H w J ≤ M ^ 2 * (C * M ^ 2) *
      ((∑ i ∈ I.map e, meanHit G x r μ H w {i}) / volumeScale ν s) ^ (rate p ^ 4) := by
  let A := pinnedExperiment (coupling G) x r w H mH
  let μ := densityMeasure (ρ.prod (stdGaussian E)) g
  have : IsProbabilityMeasure μ := he.input.isProbabilityMeasure
  have hv : 0 < volumeScale ν s := by
    have := IsingI.BoxHit.density_pos ν hs
    unfold volumeScale
    positivity
  have hm : ∀ᵐ u ∂ρ, opposite (coupling G) (H u) x
      (fun σ τ => volume G x (I.map e) (volumeScale ν s) σ τ ^ 4) ≤ max K K₀ := by
    filter_upwards [hH] with u hu
    exact (h4 G hs hwindow I x (H u) hI hx hu).trans (le_max_right _ _)
  have hb := (he.mono (le_max_left K K₀)).hit_le_mass_ae hC
    (hit_nonneg G x J) (hit_le_one G x J) (volume_nonneg G x (I.map e) hv.le) hm hh
  have hmu (F : (V → Bool) → (V → Bool) → ℝ) :
      (∫ z, opposite (coupling G) (updated H r w z) x F ∂μ) =
        ∫ z, g z * A.full F z ∂ρ.prod (stdGaussian E) := by
    rw [← show (∫ z, A.full F z ∂μ) = ∫ z, g z * A.full F z ∂ρ.prod (stdGaussian E) from
      he.input.integral_densityMeasure _]
    exact integral_congr_ae (Eventually.of_forall fun z => (pinned_full _ _ mH _ hw _ z).symm)
  change (∫ z, opposite _ _ _ _ ∂μ) ≤ _
  rw [← integral_opposite_volume G mH x r hw μ, hmu, hmu]
  exact hb

end UniqueCFT.Erasure
end
