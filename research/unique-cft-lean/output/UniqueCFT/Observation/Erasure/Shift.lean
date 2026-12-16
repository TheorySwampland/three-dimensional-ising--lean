module

public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.SignalAverage
public import UniqueCFT.Observation.GaussianShift
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
A uniform projection estimate under every fixed shift also holds under a
conditional finite Gaussian mixture. The input prior is allowed to depend
arbitrarily on the exterior record.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open MeasureTheory Real Filter UniqueCFT.Observation

open ProbabilityTheory Mixture

variable {B ι Ω E : Type*} [MeasurableSpace B] [Fintype ι] [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem finite_average_square (p : Ω → ℝ) (w : ι → ℝ) (u : ι → Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hw : ∀ i, 0 ≤ w i)
    {K : ℝ} (hK : ∀ j, ∑ i, w i * u i j ^ 2 ≤ K) :
    (∑ i, w i * (∑ j, p j * u i j) ^ 2) ≤ K := by
  calc
    _ ≤ ∑ i, w i * (∑ j, p j * u i j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      exact (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (p := u i)
        (fun j _ => hp j) hp1 (fun _ _ => Set.mem_univ _)
    _ = ∑ j, p j * ∑ i, w i * u i j ^ 2 := by
      simp only [Finset.mul_sum, mul_left_comm (w _) (p _)]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, p j * K := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hK j) (hp j)
    _ = K := by rw [← Finset.sum_mul, hp1, one_mul]

omit [BorelSpace E] in
private theorem conditional_test_integrable (u : E → ℝ) (hu : Measurable u)
    (hb : ∀ x, |u x| ≤ 1) (f : E → ℝ)
    (hf : Integrable f (stdGaussian E)) :
    Integrable (fun y => f y * u y) (stdGaussian E) := by
  refine hf.norm.mono' (hf.aemeasurable.mul hu.aemeasurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [norm_mul, Real.norm_eq_abs (u y)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb y)

theorem integral_density_test (p : Ω → ℝ) (T : Ω → E) (u : E → ℝ)
    (hu : Measurable u) (hb : ∀ x, |u x| ≤ 1) :
    (∫ y, density p T y * u y ∂stdGaussian E) =
      ∑ j, p j * ∫ y, u (y + T j) ∂stdGaussian E := by
  simp only [density, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ =>
    (conditional_test_integrable u hu hb _ (Gaussian.integrable_kernel (T j))).const_mul (p j))]
  simp only [integral_const_mul, Gaussian.integral_kernel_mul_test _ _ hu]

/-- Uniform weighted square summability for tests of observations from
a mismatched conditional Gaussian mixture. -/
theorem sum_sq_conditional_le (ρ : Measure B) [IsProbabilityMeasure ρ] (q : B → Ω → ℝ)
    (T : Ω → E) (mq : ∀ j, Measurable fun b => q b j)
    (hq : ∀ b j, 0 ≤ q b j) (sq : ∀ b, ∑ j, q b j = 1)
    (w : ι → ℝ) (F : ι → B × E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i z, |F i z| ≤ 1)
    {K : ℝ} (hK : ∀ᵐ b ∂ρ, ∀ a : E,
      (∑ i, w i * (∫ y, F i (b, y + a) ∂stdGaussian E) ^ 2) ≤ K) :
    (∑ i, w i * (∫ z, F i z ∂densityMeasure (ρ.prod (stdGaussian E))
      (conditionalDensity q T)) ^ 2) ≤ K := by
  let G := conditionalDensity q T
  let H (i : ι) (b : B) := ∫ y, G (b, y) * F i (b, y) ∂stdGaussian E
  have hG := isDensity_conditionalDensity ρ q T mq hq sq
  have hi (i : ι) : Integrable (fun z => G z * F i z) (ρ.prod (stdGaussian E)) := by
    refine hG.integrable.norm.mono'
      (hG.integrable.aemeasurable.mul (hm i).aemeasurable).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs (F i z)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb i z)
  have he (i : ι) :
      (∫ z, F i z ∂densityMeasure (ρ.prod (stdGaussian E)) (conditionalDensity q T)) =
        ∫ b, H i b ∂ρ := by
    rw [hG.integral_densityMeasure]
    exact integral_prod _ (hi i)
  have hH (i : ι) : MemLp (H i) 2 ρ := by
    refine MemLp.of_bound (hi i).integral_prod_left.aestronglyMeasurable 1
      (Eventually.of_forall fun b => ?_)
    have hg := isDensity (q b) T (hq b) (sq b)
    change ‖∫ y, density (q b) T y * F i (b, y) ∂stdGaussian E‖ ≤ 1
    refine (norm_integral_le_of_norm_le hg.integrable ?_).trans_eq hg.integral_eq_one
    exact Eventually.of_forall fun y => by
      change ‖density (q b) T y * F i (b, y)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (density_pos _ _ (hq b) (sq b) y).le,
        Real.norm_eq_abs (F i _)]
      exact mul_le_of_le_one_right (density_pos _ _ (hq b) (sq b) y).le (hb i _)
  simp only [he]
  apply Signal.sum_sq_integral_le ρ w H hw hH
  filter_upwards [hK] with b h
  have htest (i : ι) : H i b = ∑ j, q b j * ∫ y, F i (b, y + T j) ∂stdGaussian E :=
    integral_density_test (q b) T (fun y => F i (b, y))
      ((hm i).comp (measurable_const.prodMk measurable_id)) (fun y => hb i _)
  simp only [htest]
  exact finite_average_square (q b) w (fun i j => ∫ y, F i (b, y + T j) ∂stdGaussian E)
    (hq b) (sq b) hw (fun j => h (T j))

end UniqueCFT.Erasure
end
