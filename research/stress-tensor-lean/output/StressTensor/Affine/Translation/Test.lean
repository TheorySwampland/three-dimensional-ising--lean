module

public import StressTensor.Affine.Translation.Disintegration

/-! The test may depend jointly on the spin configuration and the
observed low modes. Averaging in the high report leaves this dependence
unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

variable {Ω E B F : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) {p : Ω → ℝ}

def testMean (p : Ω → ℝ) (U : Ω → E) (g : B → Ω → ℝ) (x : E) :=
  mean p U (g (Local.retained L x)) x

@[simp] theorem testMean_join (p : Ω → ℝ) (U : Ω → E) (g : B → Ω → ℝ) (y : B) (w : F) :
    testMean L p U g (join L y w) = mean p U (g y) (join L y w) := by
  simp only [testMean, Local.retained, split_join]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def testReading (p : Ω → ℝ) (S V U : Ω → E) (g : B → Ω → ℝ) :=
  ∑ i, p i * ∫ w, Local.score p S V (w+U i) * g (Local.retained L (w+U i)) i ∂stdGaussian E

def TestBound (p : Ω → ℝ) (S V U : Ω → E) (d : ℝ) : Prop :=
  ∀ g : B → Ω → ℝ, (∀ i, Measurable (fun y => g y i)) → (∀ y i, |g y i| ≤ 1) →
    |testReading L p S V U g| ≤ d

omit [BorelSpace E] [FiniteDimensional ℝ B] [BorelSpace B] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] in
theorem TestBound.mono {S V U : Ω → E} {d d' : ℝ} (h : TestBound L p S V U d)
    (hd : d ≤ d') : TestBound L p S V U d' :=
  fun g hm hg => (h g hm hg).trans hd

variable (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (U : Ω → E) {g : B → Ω → ℝ}
    (hm : ∀ i, Measurable (fun y => g y i)) (hg : ∀ y i, |g y i| ≤ 1)
include hp h1 hm hg

theorem testMean_memLp :
    MemLp (testMean L p U g) 2 (Local.reportLaw p U) := by
  let := Local.probability_report p U hp h1
  have hr := Gaussian.measurePreserving_split_fst L
  have hf : Measurable (testMean L p U g) := by
    unfold testMean mean
    apply Finset.measurable_sum
    intro i _
    have hc : Measurable (fun y => Mixture.posterior p U y i) := by
      unfold Mixture.posterior
      exact (measurable_const.mul (Gaussian.continuous_kernel _).measurable).div
        (contDiff_density _ _).continuous.measurable
    exact hc.mul ((hm i).comp hr.measurable)
  exact MemLp.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (abs_mean_le p U _ hp h1 (hg _) x))

theorem testReading_eq (S V : Ω → E) :
    testReading L p S V U g =
      ∫ x, Local.score p S V x * testMean L p U g x ∂Local.reportLaw p U := by
  let Z := fun i x => Local.score p S V x * g (Local.retained L x) i
  have hret := (Gaussian.measurePreserving_split_fst L).measurable
  have hg' (i) : Measurable (fun x => g (Local.retained L x) i) := (hm i).comp hret
  have hZ (i) : Measurable (Z i) :=
    (Local.continuous_score p S V hp h1).measurable.mul (hg' i)
  have hi (i) : Integrable (fun w => Z i (w + U i)) (stdGaussian E) := by
    refine (Local.score_shift_memLp p S V hp h1 (U i)).integrable_mul
      (show MemLp (fun w => g (Local.retained L (w + U i)) i) 2 (stdGaussian E) from ?_)
    exact MemLp.of_bound (((hg' i).comp (measurable_id.add
      (measurable_const (a := U i)))).aestronglyMeasurable) 1
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (hg _ i))
  have he (x) : density p U x * (Local.score p S V x * testMean L p U g x) =
      ∑ i, p i * (Gaussian.kernel (U i) x * Z i x) := by
    rw [testMean, mean, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm _ (Local.score _ _ _ _), ← mul_assoc (density _ _ _),
      mul_comm (density _ _ _) (posterior _ _ _ _), posterior_mul_density _ _ _
        (density_pos p U hp h1 _).ne']
    unfold Z
    ring
  rw [Local.reportLaw, (isDensity p U hp h1).integral_densityMeasure]
  simp only [expectation, he]
  rw [integral_finsetSum _ (fun i _ =>
    (Local.integrable_shifted (U i) _ (hZ i) (hi i)).const_mul (p i))]
  simp only [integral_const_mul, Gaussian.integral_kernel_mul_test _ _ (hZ _)]
  rfl

end StressTensor.Affine.Translation
end


