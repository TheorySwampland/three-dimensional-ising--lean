module

public import UniqueCFT.Lattice.Transfer.Posterior
public import UniqueCFT.Observation.Entropy.Moment
import UniqueCFT.Observation.CellCovariance

/-!
# Uniform prediction from a finite-dimensional projection

After multiplying the posterior prediction by its true likelihood,
the test function only appears as a bounded signed weight on each
configuration. The approximation error is thus controlled by a single
amplified second moment and the mean square of the discarded overlap.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open MeasureTheory ProbabilityTheory
open UniqueCFT.Observation Mixture
open scoped RealInnerProductSpace

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p u : Ω → ℝ} {S T : Ω → E} {K : ℝ}

/-- The second moment of the part of the replica overlap lost by projection. -/
def overlapError (p : Ω → ℝ) (S T : Ω → E) : ℝ :=
  ∑ i, ∑ j, p i * p j * (⟪S i, S j⟫ - ⟪T i, T j⟫) ^ 2

/-- T is the restriction of S to a common orthogonal subspace.
No choice of basis or dimension is required. -/
def Projects (S T : Ω → E) : Prop := ∀ i j, ⟪S i, T j⟫ = ⟪T i, T j⟫

private def expSecond (p : Ω → ℝ) (S : Ω → E) : ℝ :=
  ∑ i, ∑ j, p i * p j * Real.exp ⟪S i, S j⟫ ^ 2

private theorem weighted_overlap (hp : ∀ i, 0 ≤ p i) (S T U : Ω → E) :
    (∑ i, ∑ j, p i * p j * (|⟪S i, S j⟫ - ⟪T i, T j⟫| * Real.exp ⟪U i, U j⟫)) ≤
      Real.sqrt (overlapError p S T) * Real.sqrt (expSecond p U) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun z : Ω × Ω => Real.sqrt (p z.1 * p z.2) * |⟪S z.1, S z.2⟫ - ⟪T z.1, T z.2⟫|)
    (fun z : Ω × Ω => Real.sqrt (p z.1 * p z.2) * Real.exp ⟪U z.1, U z.2⟫)
  have he (i j : Ω) : Real.sqrt (p i * p j) ^ 2 = p i * p j :=
    Real.sq_sqrt (mul_nonneg (hp _) (hp _))
  have hm (i j : Ω) (a b : ℝ) :
      (Real.sqrt (p i * p j) * a) * (Real.sqrt (p i * p j) * b) = p i * p j * (a * b) := by
    rw [mul_mul_mul_comm, ← sq, he]
  simpa only [Fintype.sum_prod_type, hm, mul_pow, he, sq_abs, overlapError, expSecond] using h

private theorem exp_diff (a b : ℝ) :
    Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, sub_add_cancel] at h
  linarith only [h]

private theorem abs_exp_diff (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp a + |a - b| * Real.exp b := by
  rw [abs_le]
  constructor
  · have h := (exp_diff b a).trans
      (mul_le_mul_of_nonneg_right (neg_le_abs (a - b) |>.trans' (by linarith : b - a ≤ -(a - b)))
        (Real.exp_pos b).le)
    linarith only [h, mul_nonneg (abs_nonneg (a - b)) (Real.exp_pos a).le]
  · exact (exp_diff a b).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem overlap_project (p : Ω → ℝ) (ht : Projects S T) :
    overlap p p S T = overlap p p T T := by
  unfold Projects at ht
  simp only [overlap, ht]

private theorem projected_second_le (p : Ω → ℝ) (ht : Projects S T) :
    overlap p p T T ≤ overlap p p S S := by
  have h := integral_nonneg (μ := stdGaussian E)
    (f := fun y => (density p S y - density p T y)^2) (fun _ => sq_nonneg _)
  rw [integral_density_sub_sq, overlap_project p ht] at h
  linarith only [h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem expSecond_eq (p : Ω → ℝ) (S : Ω → E) :
    expSecond p S = overlap p p (fun i => Real.sqrt 2 • S i) (fun i => Real.sqrt 2 • S i) := by
  have he (a : ℝ) : Real.exp a ^ 2 = Real.exp (Real.sqrt 2 * (Real.sqrt 2 * a)) := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num), two_mul, Real.exp_add, sq]
  simp only [expSecond, overlap, real_inner_smul_left, real_inner_smul_right, he]

private theorem expSecond_projected_le (p : Ω → ℝ) (ht : Projects S T) :
    expSecond p T ≤ expSecond p S := by
  rw [expSecond_eq, expSecond_eq]
  apply projected_second_le
  intro i j
  unfold Projects at ht
  simp only [real_inner_smul_left, real_inner_smul_right, ht]

/-- Uniform over all bounded tests, including tests selected separately
on each lattice and tests supported outside the observed domain. -/
theorem density_projection_sq (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, |u i| ≤ 1)
    (ht : Projects S T)
    (hK : RpowBound (stdGaussian E) (density p (fun i => Real.sqrt 2 • S i)) 2 K) :
    (∫ y, (density (p * u) S y - density (p * u) T y)^2 ∂stdGaussian E) ≤
      2 * Real.sqrt (overlapError p S T) * Real.sqrt K := by
  have hs : expSecond p S ≤ K := by
    rw [expSecond_eq, ← integral_density_sq]
    simpa only [Real.rpow_two] using hK.integral_le
  have hu' : expSecond p T ≤ K := (expSecond_projected_le p ht).trans hs
  rw [integral_density_sub_sq, overlap_project _ ht]
  rw [show ∀ a b : ℝ, a - 2 * b + b = a - b by intros; ring]
  have hsum := add_le_add (weighted_overlap hp S T S) (weighted_overlap hp S T T)
  refine le_trans ?_ (hsum.trans ?_)
  · simp only [overlap, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Pi.mul_apply, ← mul_add, ← mul_sub]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_mul_mul_comm (p i) (u i), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp i) (hp j))
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    rw [mul_add]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (hu j)).trans (hu i))).trans (abs_exp_diff _ _)
  · rw [two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') (Real.sqrt_nonneg _))

/-- Uniform signed likelihood approximation, with the error integrated
against the ambient Gaussian law. -/
theorem likelihood_projection (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, |u i| ≤ 1)
    (ht : Projects S T)
    (hK : RpowBound (stdGaussian E) (density p (fun i => Real.sqrt 2 • S i)) 2 K) :
    (∫ y, |density (p * u) S y - density (p * u) T y| ∂stdGaussian E) ≤
      Real.sqrt (2 * Real.sqrt (overlapError p S T) * Real.sqrt K) := by
  let f (y : E) := density (p * u) S y - density (p * u) T y
  have hi : Integrable f (stdGaussian E) := (integrable_density _ _).sub (integrable_density _ _)
  have h₂ : MemLp f 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr (integrable_density_sub_sq _ _ _ _)
  have hu' := density_projection_sq hp hu ht hK
  exact integral_abs_le_of_sq h₂ (Real.sqrt_nonneg _) (hu'.trans_eq
    (Real.sq_sqrt (by positivity)).symm)

/-- Replace the signed likelihood of the full report by its projection. -/
theorem prediction_le_projection (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, |u i| ≤ 1)
    (ht : Projects S T)
    (hK : RpowBound (stdGaussian E) (density p (fun i => Real.sqrt 2 • S i)) 2 K) :
    Transfer.prediction p S u ≤
      Real.sqrt (2 * Real.sqrt (overlapError p S T) * Real.sqrt K) + Transfer.prediction p T u := by
  have hi : Integrable (fun y => density (p * u) S y - density (p * u) T y) (stdGaussian E) :=
    (integrable_density _ _).sub (integrable_density _ _)
  refine le_trans ?_ (add_le_add_left (likelihood_projection hp hu ht hK)
    (Transfer.prediction p T u))
  unfold Transfer.prediction
  rw [← integral_add hi.abs (integrable_density _ _).abs]
  exact integral_mono (integrable_density _ _).abs (hi.abs.add (integrable_density _ _).abs)
    (fun y => (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (density (p * u) S y)
      (density (p * u) T y))))

end UniqueCFT.Sharp

end
