module

public import UniqueCFT.Lattice.Observation.Pinned

/-!
From a hit estimate in an erased box to an integrated covariance under
the actual data law. The two sign probabilities need a common lower bound
only after restoring the observations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Graph V L) {H : B → V → ℝ} (mH : ∀ i, Measurable fun b => H b i)
    (x : V) (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {v c C K p : ℝ}

/-- The normalized covariance mass of the receiver set. -/
def covarianceMass (J : V → V → ℝ) (h : V → ℝ) (x : V) (I : Finset V) (v : ℝ) : ℝ :=
  (∑ i ∈ I, (DSS.correlation J h x i - DSS.mean J h x * DSS.mean J h i)) / v

theorem pinProb_le_one {U : Type*} [Fintype U] [DecidableEq U]
    (J : U → U → ℝ) (h : U → ℝ) (y : U) (a : Bool) : pinProb J h y a ≤ 1 := by
  have he := pinProb_add J h y
  cases a <;> linarith [pinProb_pos J h y true, pinProb_pos J h y false]

include mH hw in
omit [FiniteDimensional ℝ E] in
theorem integrable_covarianceMass {μ : Measure (B × E)} [IsFiniteMeasure μ]
    (I : Finset V) (v : ℝ) :
    Integrable (fun z => covarianceMass (coupling G) (updated H r w z) x I v) μ := by
  let A := pinnedExperiment (coupling G) x r w H mH
  let P (a : Bool) := fun z => pinProb (coupling G) (updated H r w z) x a
  have hm (a : Bool) : Measurable (P a) :=
    measurable_pinProb (coupling G) x (measurable_updated mH r w) a
  have he (z : B × E) :
      covarianceMass (coupling G) (updated H r w z) x I v =
        4 * P true z * P false z * A.full (volume G x I v) z := by
    rw [covarianceMass, ← volume_covariance G]
    exact congrArg (4 * P true z * P false z * ·)
      (pinned_full _ _ mH _ hw _ z).symm
  have hi : Integrable (fun z => 4 * P true z * P false z) μ := by
    refine Integrable.of_bound
      ((measurable_const.mul (hm true)).mul (hm false)).aestronglyMeasurable 4 ?_
    refine Eventually.of_forall fun z => ?_
    have ht : 0 < P true z := pinProb_pos _ _ _ _
    have hf : 0 < P false z := pinProb_pos _ _ _ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (pinProb_le_one _ _ _ _)).trans
      (mul_le_of_le_one_right (by norm_num) (pinProb_le_one _ _ _ _))
  exact (A.integrable_weight_full _ hi).congr (Eventually.of_forall fun z => (he z).symm)

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {g : B × E → ℝ}

include hw in
/-- Contact estimate for a finite pinned model with arbitrarily distributed
exterior data. The fourth moment and hit-to-volume comparison are assumptions
only on the erased model. -/
theorem hit_le_covarianceMass (J I : Finset V) (hv : 0 < v) (hc : 0 < c) (hC : 1 ≤ C)
    (he : (pinnedExperiment (coupling G) x r w H mH).Estimates ρ g p K)
    (h4 : ∀ᵐ b ∂ρ, opposite (coupling G) (H b) x
      (fun σ τ => volume G x I v σ τ ^ 4) ≤ K)
    (hh : ∀ᵐ b ∂ρ, opposite (coupling G) (H b) x (hit G x J) ≤
      C * opposite (coupling G) (H b) x (volume G x I v))
    (hpin : ∀ᵐ z ∂densityMeasure (ρ.prod (stdGaussian E)) g, ∀ a,
      c ≤ pinProb (coupling G) (updated H r w z) x a) :
    let μ := densityMeasure (ρ.prod (stdGaussian E)) g
    (∫ z, opposite (coupling G) (updated H r w z) x (hit G x J) ∂μ) ≤
      (K ^ 2 * (C * K ^ 2)) *
        ((∫ z, covarianceMass (coupling G) (updated H r w z) x I v ∂μ) /
          (4 * c ^ 2)) ^ (rate p ^ 4) := by
  let μ := densityMeasure (ρ.prod (stdGaussian E)) g
  let A := pinnedExperiment (coupling G) x r w H mH
  have : IsProbabilityMeasure μ := he.input.isProbabilityMeasure
  have hi := (integrable_covarianceMass G mH x r hw (μ := μ) I v).div_const (4 * c ^ 2)
  have hf : ∀ᵐ z ∂μ, A.full (volume G x I v) z ≤
      covarianceMass (coupling G) (updated H r w z) x I v / (4 * c ^ 2) := by
    filter_upwards [hpin] with z hz
    rw [show A.full (volume G x I v) z = _ from pinned_full _ _ mH _ hw _ z]
    exact volume_le_covariance G _ x I hv hc (hz true) (hz false)
  have h := he.hit_le_cost hC (hit_nonneg G x J) (hit_le_one G x J) (volume_nonneg G x I hv.le)
    h4 hh hi hf
  rw [integral_div] at h
  simpa only [pinned_full _ _ mH _ hw] using h

end UniqueCFT.Erasure
end
