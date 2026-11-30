module

public import NonzeroQFT.JointMeasure
public import NonzeroQFT.JointMeasureLocalDensity
public import NonzeroQFT.JointMeasureRiemann

/-! Local measure domination from pointwise bounds on the masses of mesh cells. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal NNReal

/-- A cell-volume bound for every lattice tuple in an open test region transfers
to its Radon measure limit, with the same density bound. -/
theorem CutoffJointConvergenceAlong.restrict_measure_le_of_cellBound
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (hle : l ≤ atTop) (ha : IsMesh a) {n : ℕ} {ρ : Measure (Config 2 n)}
    (hρ : RepresentsJointMeasure M n ρ) {U : Set (Config 2 n)} (hU : IsOpen U)
    (C : ℝ≥0)
    (hcell : ∀ᶠ j in atTop, ∀ z : Fin n → Site, (fun i => latticePoint (a j) (z i)) ∈ U →
      ‖cutoffSpinCorrelation ν.val p (a j) z‖ ≤ (C : ℝ) * (a j) ^ (3 * n)) :
    ρ.restrict U ≤ (C : ℝ≥0∞) • volume.restrict U := by
  let : ρ.Regular := hρ.1
  apply NonzeroQFT.measure_restrict_le_smul_of_integral_contDiff_le ρ volume hU C
  intro f hf hs hUtest hpos
  let t := (hs.toSchwartzMap hf).postcompCLM Complex.ofRealCLM
  have ht (x) : t x = (f x : ℂ) := rfl
  have hts : HasCompactSupport (t : Config 2 n → ℂ) := hs.comp_left (g := Complex.ofReal) rfl
  have hReal : (M n t).re = ∫ x, f x ∂ρ := by
    rw [(hρ.2 t hts).2]
    simp only [ht, integral_complex_ofReal, Complex.ofReal_re]
  rw [← hReal]
  have hleft := (Complex.continuous_re.tendsto (M n t)).comp (hc n t)
  have hright := ((tendsto_joint_latticeRiemannSum ha hf.continuous hs).const_mul (C : ℝ)).mono_left hle
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [hcell.filter_mono hle] with j hj
  let X (z : Fin n → Site) : Config 2 n := fun i => latticePoint (a j) (z i)
  have hsamp := summable_norm_joint_latticePoint (ha.1 j) n t
  have hsum : Summable (fun z : Fin n → Site => f (X z)) := by
    simpa only [ht, Complex.norm_real, Real.norm_of_nonneg (hpos _), X] using hsamp
  have hleftSum := (hasSum_cutoffSpinCorrelation ν.val p (a j) t hsamp).mapL Complex.reCLM
  have hrightSum := (hsum.mul_left ((a j) ^ (3 * n))).hasSum.mul_left (C : ℝ)
  apply le_of_tendsto_of_tendsto' hleftSum hrightSum
  intro A
  apply Finset.sum_le_sum
  intro z _
  change ((cutoffSpinCorrelation ν.val p (a j) z : ℂ) * t (X z)).re ≤
    C * ((a j) ^ (3*n) * f (X z))
  rw [ht, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc]
  by_cases hz : X z ∈ U
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hj z hz)) (hpos _)
  · have hzero := Function.notMem_support.mp (fun h => hz (hUtest (subset_tsupport _ h)))
    rw [hzero, mul_zero, mul_zero]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
