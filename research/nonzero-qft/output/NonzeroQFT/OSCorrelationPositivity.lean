module

public import NonzeroQFT.FreeTupleMoment
public import NonzeroQFT.GriffithsBox
public import NonzeroQFT.OSGrowth

/-! Ferromagnetic positivity for arbitrary tuples of sites under the limiting free state. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter
open scoped Topology

/-- The first Griffiths inequality persists in the infinite free state for
every ordered tuple, allowing repeated sites. -/
theorem IsFreeBoundaryState.integral_prod_spinValue_nonneg {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hβ : 0 ≤ β) {n : ℕ} (z : Fin n → Site) :
    0 ≤ ∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure := by
  apply ge_of_tendsto (hν.tendsto_boxTupleMoment z)
  filter_upwards [eventually_subset_box (Finset.univ.image z)] with r hr
  exact boxTupleMoment_nonneg β hβ r z fun i => hr (Finset.mem_image_of_mem z (Finset.mem_univ i))

/-- On positive meshes all coefficients of the critical spin correlation
measure are nonnegative. -/
theorem CriticalState.cutoffSpinCorrelation_nonneg (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (z : Fin n → Site) :
    0 ≤ cutoffSpinCorrelation ν.val p a z := by
  unfold cutoffSpinCorrelation
  apply mul_nonneg (pow_nonneg _ _)
    (ν.property.integral_prod_spinValue_nonneg criticalBeta_nonneg z)
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg ha.le _)

/-- A factorial moment bound for the single decaying reference source controls
all critical cutoff correlations on positive meshes. -/
theorem CriticalState.weightedCorrelationGrowth (ν : CriticalState) {p : NormalizationProbe}
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hw : WeightedMomentGrowth ν.val p a) :
    WeightedCorrelationGrowth ν.val p a :=
  hw.weightedCorrelationGrowth fun _ => Eventually.of_forall fun j z =>
    ν.cutoffSpinCorrelation_nonneg p (ha j) z

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
