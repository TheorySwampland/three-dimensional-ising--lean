module

public import NonzeroQFT.OSCorrelationPositivity
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Atomic joint correlation measures on the mesh lattice. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped BigOperators ENNReal Topology

/-- The joint correlation measure at a lattice cutoff places one atom at each ordered
tuple of mesh points, with weight equal to its probe-normalized spin correlation. -/
def cutoffJointMeasure (ν : CriticalState) (p : NormalizationProbe) (a : ℝ)
    (n : ℕ) : Measure (Config 2 n) :=
  Measure.sum fun z : Fin n → Site =>
    ENNReal.ofReal (cutoffSpinCorrelation ν.val p a z) •
      Measure.dirac (fun i => latticePoint a (z i))

private theorem abs_cutoffSpinCorrelation_le (ν : CriticalState) (p : NormalizationProbe)
    (a : ℝ) {n : ℕ} (z : Fin n → Site) :
    |cutoffSpinCorrelation ν.val p a z| ≤ |(normalization ν p a)⁻¹ * a ^ 3| ^ n := by
  unfold cutoffSpinCorrelation
  rw [abs_mul, abs_pow]
  apply mul_le_of_le_one_right (by positivity)
  refine abs_integral_le_integral_abs.trans ?_
  have hspin (σ : SpinConfiguration) (i : Fin n) : |spinValue σ (z i)| = 1 := by
    unfold spinValue
    split <;> norm_num
  simp [Finset.abs_prod, hspin]

private theorem summable_cutoffJointMeasure_norm (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Test 2 n) :
    Summable fun z : Fin n → Site =>
      (ENNReal.ofReal (cutoffSpinCorrelation ν.val p a z)).toReal *
        ‖f (fun i => latticePoint a (z i))‖ := by
  have hs := (summable_norm_joint_latticePoint ha n f).mul_left
    (|(normalization ν p a)⁻¹ * a ^ 3| ^ n)
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) hs
  rw [ENNReal.toReal_ofReal (ν.cutoffSpinCorrelation_nonneg p ha z)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans (abs_cutoffSpinCorrelation_le ν p a z)

/-- At positive mesh the atomic joint correlation measure integrates all Schwartz tests. -/
theorem integrable_cutoffJointMeasure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Test 2 n) :
    Integrable (fun x => f x) (cutoffJointMeasure ν p a n) :=
  integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) (summable_cutoffJointMeasure_norm ν p ha f)

/-- The atomic measure integral gives the original cutoff joint moment on each test. -/
theorem integral_cutoffJointMeasure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Test 2 n) :
    ∫ x, f x ∂cutoffJointMeasure ν p a n = cutoffJointMoment ν.val p a n f := by
  have h := hasSum_integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    (summable_cutoffJointMeasure_norm ν p ha f)
  apply h.unique
  simpa only [ENNReal.toReal_ofReal (ν.cutoffSpinCorrelation_nonneg p ha _), Complex.real_smul] using
    hasSum_cutoffSpinCorrelation ν.val p a f (summable_norm_joint_latticePoint ha n f)

/-- Every point has a finite-measure neighborhood, as a Schwartz bump dominates
the indicator of a closed ball about the point. -/
theorem isLocallyFiniteMeasure_cutoffJointMeasure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : IsLocallyFiniteMeasure (cutoffJointMeasure ν p a n) := by
  refine ⟨fun x => ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩⟩
  let b : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
  let f : Test 2 n := (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM
  have hint := integrable_cutoffJointMeasure ν p ha f
  rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine (lintegral_mono fun y => ?_).trans_lt hint.2
  by_cases hy : y ∈ Metric.closedBall x 1
  · have hfy : f y = 1 := by
      change ((b y : ℝ) : ℂ) = 1
      rw [b.one_of_mem_closedBall hy, Complex.ofReal_one]
    simp [Set.indicator_of_mem hy, hfy]
  · simp [hy]

/-- The cutoff correlation measure is regular on the Euclidean configuration space. -/
theorem regular_cutoffJointMeasure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : (cutoffJointMeasure ν p a n).Regular := by
  have := isLocallyFiniteMeasure_cutoffJointMeasure ν p ha n
  infer_instance

/-- Nonnegative real parts of joint tests give nonnegative real parts of the
joint distribution limit of the positive cutoff measures. -/
theorem CutoffJointConvergenceAlong.re_nonneg {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {M : MomentDistribution}
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    {n : ℕ} (f : Test 2 n) (hf : ∀ x, 0 ≤ (f x).re) : 0 ≤ (M n f).re := by
  apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hc n f))
  intro j
  change 0 ≤ RCLike.re (cutoffJointMoment ν.val p (a j) n f)
  rw [← integral_cutoffJointMeasure ν p (ha j), ← integral_re
    (integrable_cutoffJointMeasure ν p (ha j) f)]
  exact integral_nonneg hf

/-- Real joint tests have real values in a joint distribution limit of the cutoff measures. -/
theorem CutoffJointConvergenceAlong.im_eq_zero_of_real {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {M : MomentDistribution}
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    {n : ℕ} (f : Test 2 n) (hf : ∀ x, (f x).im = 0) : (M n f).im = 0 := by
  apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hc n f))
  apply tendsto_const_nhds.congr
  intro j
  change 0 = RCLike.im (cutoffJointMoment ν.val p (a j) n f)
  rw [← integral_cutoffJointMeasure ν p (ha j), ← integral_im
    (integrable_cutoffJointMeasure ν p (ha j) f)]
  simp only [show (fun x => RCLike.im (f x)) = (fun _ => 0) from funext hf, integral_zero]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
