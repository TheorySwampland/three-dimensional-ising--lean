module

public import UniqueCFT.Observation.MixtureMoment
public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! The squared density has a power series with nonnegative coefficients
even for a varying conditional prior. A spatial estimate on the contractions
thus gives an explicit amplified second moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

variable {X Ω E : Type*} [MeasurableSpace X] [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contraction_self_smul (p : Ω → ℝ) (S : Ω → E) (t : ℝ) (n : ℕ) :
    contraction p p (fun i => t • S i) (fun i => t • S i) n =
      (t ^ 2) ^ n * contraction p p S S n := by
  simp only [contraction, real_inner_smul_left, real_inner_smul_right, ← mul_assoc t t,
    ← sq, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable [FiniteDimensional ℝ E]

theorem contraction_self_nonneg (p : Ω → ℝ) (S : Ω → E) (n : ℕ) :
    0 ≤ contraction p p S S n := by
  rw [← sum_moment_mul p p S S (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [MeasurableSpace E] [BorelSpace E]
  (ρ : Measure X) [IsProbabilityMeasure ρ] (p : X → Ω → ℝ) (S : Ω → E)
  (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
  (h1 : ∀ x, ∑ i, p x i = 1)

include mp hp h1

theorem hasSum_conditional_contraction :
    HasSum (fun n => (∫ x, contraction (p x) (p x) S S n ∂ρ) / n.factorial)
      (∫ z, conditionalDensity p S z ^ 2 ∂ρ.prod (stdGaussian E)) := by
  let A := fun (n : ℕ) (x : X) => contraction (p x) (p x) S S n / n.factorial
  let D := fun x => ∫ y, density (p x) S y ^ 2 ∂stdGaussian E
  have hsum (x : X) : HasSum (fun n => A n x) (D x) := by
    unfold D
    rw [integral_density_sq]
    exact hasSum_contraction (p x) (p x) S S
  have hi := integrable_conditionalDensity_sq ρ p S mp hp h1
  have hd : Integrable D ρ := hi.integral_prod_left
  have hm (n : ℕ) : AEStronglyMeasurable (A n) ρ := by
    refine Measurable.aestronglyMeasurable ?_
    unfold A contraction
    fun_prop
  have hbound (n : ℕ) : ∀ᵐ x ∂ρ, ‖A n x‖ ≤ A n x := by
    refine Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg ?_).le
    exact div_nonneg (contraction_self_nonneg _ _ _) (Nat.cast_nonneg _)
  have hs : Integrable (fun x => ∑' n, A n x) ρ :=
    hd.congr (Filter.Eventually.of_forall fun x => (hsum x).tsum_eq.symm)
  rw [integral_prod _ hi]
  refine (hasSum_integral_of_dominated_convergence A hm hbound
    (Filter.Eventually.of_forall fun x => (hsum x).summable) hs
    (Filter.Eventually.of_forall hsum)).congr_fun fun n => ?_
  simp only [A, integral_div]

/-- The same spatial bound works for every amplitude below the radius
of convergence. -/
theorem conditional_second_of_contraction {r t : ℝ} (hr : 0 ≤ r) (ht : t ^ 2 * r < 1)
    (h : ∀ n, (∫ x, contraction (p x) (p x) S S n ∂ρ) ≤ r ^ n * n.factorial) :
    RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p (fun i => t • S i))
      2 (1 - t ^ 2 * r)⁻¹ := by
  constructor
  · simp only [Real.rpow_two]
    exact integrable_conditionalDensity_sq ρ p _ mp hp h1
  simp only [Real.rpow_two]
  refine hasSum_le (fun n => ?_)
    (hasSum_conditional_contraction ρ p (fun i => t • S i) mp hp h1)
    (hasSum_geometric_of_lt_one (mul_nonneg (sq_nonneg _) hr) ht)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  simp only [contraction_self_smul, integral_const_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg (sq_nonneg _) _)

end UniqueCFT.Observation.Mixture
end
