module

public import NonzeroQFT.OSAnalysis
public import NonzeroQFT.OSEnvelope
public import NonzeroQFT.OSJointSampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Growth of the joint distributions from weighted lattice spin correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- The normalized spin correlation at an ordered tuple of lattice sites,
including cell volume for each insertion. -/
def cutoffSpinCorrelation (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℝ) {n : ℕ} (z : Fin n → Site) : ℝ :=
  ((normalization ν p a)⁻¹ * a ^ 3) ^ n *
    ∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure

/-- Termwise spin expectation gives the absolutely convergent expansion of the
joint moment on every test with summable sampled values. -/
theorem hasSum_cutoffSpinCorrelation (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) {n : ℕ} (f : Test 2 n)
    (hs : Summable fun z : Fin n → Site => ‖f (fun i => latticePoint a (z i))‖) :
    HasSum (fun z : Fin n → Site =>
      (cutoffSpinCorrelation ν p a z : ℂ) * f (fun i => latticePoint a (z i)))
      (cutoffJointMoment ν p a n f) := by
  let c := ((normalization ν p a)⁻¹ * a ^ 3) ^ n
  let P (z : Fin n → Site) (σ : SpinConfiguration) := ∏ i, spinValue σ (z i)
  let v (z : Fin n → Site) := f (fun i => latticePoint a (z i))
  let F (z : Fin n → Site) (σ : SpinConfiguration) := ((c * P z σ : ℝ) : ℂ) * v z
  have hm (z) : Measurable (P z) := by
    apply Finset.measurable_prod
    intro i _
    exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply (z i))
  have hv (z σ) : ‖P z σ‖ = 1 := by
    dsimp only [P]
    rw [norm_prod]
    have hspin (x : Site) : ‖spinValue σ x‖ = 1 := by
      unfold spinValue
      split <;> norm_num
    simp [hspin]
  have hnorm (z σ) : ‖F z σ‖ = ‖c‖ * ‖v z‖ := by
    simp only [F, norm_mul, Complex.norm_real, hv, mul_one, Real.norm_eq_abs]
  have hmeas (z) : Measurable (F z) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hm z))).mul measurable_const
  have hint (z) : Integrable (F z) ν.toMeasure :=
    (integrable_const (‖c‖ * ‖v z‖)).mono' (hmeas z).aestronglyMeasurable
      (Eventually.of_forall fun σ => (hnorm z σ).le)
  have hsum : Summable fun z => ∫ σ, ‖F z σ‖ ∂ν.toMeasure := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using hs.mul_left ‖c‖
  have hcoef (z) : (∫ σ, F z σ ∂ν.toMeasure) = (cutoffSpinCorrelation ν p a z : ℂ) * v z := by
    simp only [F, integral_mul_const, integral_complex_ofReal, integral_const_mul,
      cutoffSpinCorrelation, c, P]
  have hraw (σ : SpinConfiguration) (z : Fin n → Site) :
      (∏ i, (normalization ν p a)⁻¹ * (a ^ 3 * spinValue σ (z i)) : ℝ) = c * P z σ := by
    simp only [c, P, ← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  simpa only [hcoef, cutoffJointMoment, hraw, F, v] using
    (hasSum_integral_of_summable_integral_norm hint hsum)

/-- Polynomial decay used for each insertion in the growth estimate. -/
def insertionDecay (s : ℕ) (x : Point 2) : ℝ :=
  (Real.sqrt (1 + ∑ j, x j ^ 2) ^ s)⁻¹

/-- Uniform factorial bound on finite weighted sums of lattice correlations.
The cutoff threshold may depend on arity. Each test shares the same estimate. -/
def WeightedCorrelationGrowth (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∃ (s : ℕ) (D : ℝ), 0 < s ∧ 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
    ∀ A : Finset (Fin n → Site),
      ∑ z ∈ A, ‖cutoffSpinCorrelation ν p (a j) z‖ *
        ∏ i, insertionDecay s (latticePoint (a j) (z i))
      ≤ D ^ n * Real.sqrt (n.factorial : ℝ)

/-- A bound for the weighted correlations on every finite set of tuples bounds
the entire joint functional on arbitrary complex tests. -/
theorem norm_cutoffJointMoment_le_weighted (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) {n : ℕ} (s : ℕ) (f : Test 2 n)
    (hs : Summable fun z : Fin n → Site => ‖f (fun i => latticePoint a (z i))‖)
    (B : ℝ) (hB : ∀ A : Finset (Fin n → Site),
      ∑ z ∈ A, ‖cutoffSpinCorrelation ν p a z‖ *
        ∏ i, insertionDecay s (latticePoint a (z i)) ≤ B) :
    ‖cutoffJointMoment ν p a n f‖ ≤ B * growthSeminorm (n * s) f := by
  let G := growthSeminorm (n * s) f
  let w (z : Fin n → Site) := ∏ i, insertionDecay s (latticePoint a (z i))
  let C (z : Fin n → Site) := cutoffSpinCorrelation ν p a z
  let v (z : Fin n → Site) := f (fun i => latticePoint a (z i))
  have hG : 0 ≤ G := by
    refine le_trans ?_ (weighted_norm_le_growthSeminorm (n * s) f 0)
    positivity
  have hv (z) : ‖v z‖ ≤ G * w z :=
    norm_le_growthSeminorm_mul_prod_decay s f _
  have hterm (z) : ‖(C z : ℂ) * v z‖ ≤ (‖C z‖ * w z) * G := by
    rw [norm_mul, Complex.norm_real]
    calc
      ‖C z‖ * ‖v z‖ ≤ ‖C z‖ * (G * w z) := mul_le_mul_of_nonneg_left (hv z) (norm_nonneg _)
      _ = _ := by ring
  have hsum := (hasSum_cutoffSpinCorrelation ν p a f hs).norm
  apply le_of_tendsto hsum (Eventually.of_forall fun A => ?_)
  calc
    ‖∑ z ∈ A, (C z : ℂ) * v z‖ ≤ ∑ z ∈ A, (‖C z‖ * w z) * G :=
      norm_sum_le_of_le _ fun z _ => hterm z
    _ = (∑ z ∈ A, ‖C z‖ * w z) * G := by rw [Finset.sum_mul]
    _ ≤ B * G := mul_le_mul_of_nonneg_right (hB A) hG

/-- Pointwise joint convergence on a positive mesh transfers the weighted lattice
factorial estimate to the OS II seminorm on all joint tests. -/
theorem CutoffJointConvergence.fullTestGrowth {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    (hc : CutoffJointConvergence ν p a M) (ha : ∀ j, 0 < a j)
    (hw : WeightedCorrelationGrowth ν p a) : FullTestGrowth M := by
  obtain ⟨s, D, hs, hD, h⟩ := hw
  refine ⟨s, D, hs, hD, ?_⟩
  intro n hn f
  apply le_of_tendsto (hc n f).norm
  filter_upwards [h n hn] with j hj
  exact norm_cutoffJointMoment_le_weighted ν p (a j) s f
    (summable_norm_joint_latticePoint (ha j) n f) _ hj

/-- The probe-normalized field smeared with the reference decay weight on a
finite set of sites. -/
def finiteWeightedMagnetization (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) (s : ℕ) (Λ : Finset Site)
    (σ : SpinConfiguration) : ℝ :=
  ∑ x ∈ Λ, ((normalization ν p a)⁻¹ * a ^ 3) *
    insertionDecay s (latticePoint a x) * spinValue σ x

/-- A common factorial estimate for all finite truncations of a single
polynomially decaying source at each cutoff. -/
def WeightedMomentGrowth (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∃ (s : ℕ) (D : ℝ), 0 < s ∧ 0 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
    ∀ Λ : Finset Site, (∫ σ, (finiteWeightedMagnetization ν p (a j) s Λ σ) ^ n ∂ν.toMeasure)
      ≤ D ^ n * Real.sqrt (n.factorial : ℝ)

/-- Expanding the power of the truncated source sums over every ordered tuple
in the finite set, including repetitions. -/
theorem finiteWeightedMagnetization_moment (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) (s n : ℕ) (Λ : Finset Site) :
    (∫ σ, (finiteWeightedMagnetization ν p a s Λ σ) ^ n ∂ν.toMeasure) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin n => Λ),
        cutoffSpinCorrelation ν p a z * ∏ i, insertionDecay s (latticePoint a (z i)) := by
  classical
  let c := (normalization ν p a)⁻¹ * a ^ 3
  let w (x : Site) := insertionDecay s (latticePoint a x)
  let P (z : Fin n → Site) (σ : SpinConfiguration) := ∏ i, spinValue σ (z i)
  let C (z : Fin n → Site) := c ^ n * ∏ i, w (z i)
  have hp (z) : Integrable (P z) ν.toMeasure := by
    have hm : Measurable (P z) := by
      apply Finset.measurable_prod
      intro i _
      exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply (z i))
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro σ
    have hspin (x : Site) : ‖spinValue σ x‖ = 1 := by unfold spinValue; split <;> norm_num
    simp [P, norm_prod, hspin]
  have hexp (σ : SpinConfiguration) :
      (finiteWeightedMagnetization ν p a s Λ σ) ^ n =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin n => Λ), C z * P z σ := by
    unfold finiteWeightedMagnetization
    rw [Finset.sum_pow']
    apply Finset.sum_congr rfl
    intro z _
    simp only [C, P, c, w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun z _ => (hp z).const_mul (C z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul]
  unfold cutoffSpinCorrelation
  change (c ^ n * ∏ i, w (z i)) * (∫ σ, P z σ ∂ν.toMeasure) =
    (c ^ n * (∫ σ, P z σ ∂ν.toMeasure)) * ∏ i, w (z i)
  ring

/-- Spin correlation positivity lets a uniform scalar moment bound control
the weighted total variation of the cutoff correlations. -/
theorem WeightedMomentGrowth.weightedCorrelationGrowth {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (hw : WeightedMomentGrowth ν p a)
    (hpos : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ z : Fin n → Site, 0 ≤ cutoffSpinCorrelation ν p (a j) z) :
    WeightedCorrelationGrowth ν p a := by
  classical
  obtain ⟨s, D, hs, hD, h⟩ := hw
  refine ⟨s, D, hs, hD, fun n hn => ?_⟩
  filter_upwards [h n hn, hpos n] with j hj hc
  intro A
  let Λ : Finset Site := A.biUnion (fun z => Finset.univ.image z)
  have hA : A ⊆ Fintype.piFinset (fun _ : Fin n => Λ) := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
  simp_rw [Real.norm_of_nonneg (hc _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA (fun z _ _ => ?_)).trans ?_
  · exact mul_nonneg (hc z) (Finset.prod_nonneg fun i _ => by
      unfold insertionDecay
      positivity)
  · rw [← finiteWeightedMagnetization_moment]
    exact hj Λ

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
