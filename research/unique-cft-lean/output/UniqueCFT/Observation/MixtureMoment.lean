module

public import UniqueCFT.Observation.Mixture
import Mathlib.Tactic.Ring

/-! The exact moment expansion of the squared density distance. Use any one
orthonormal basis of the common observation space. Neither the state spaces
nor the signal subspaces need to coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' ι : Type*} [Fintype Ω] [Fintype Ω'] [Fintype ι]

/-- Bilinear contraction of two order-`n` moments. -/
def contraction (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, p i * q j * ⟪S i, T j⟫ ^ n

/-- A coordinate of a tensor power. -/
def powerCoord (b : OrthonormalBasis ι ℝ E) (n : ℕ) (x : Fin n → ι) (v : E) : ℝ :=
  ∏ k, ⟪v, b (x k)⟫

/-- Coordinates of a moment tensor of the signal. -/
def moment (p : Ω → ℝ) (S : Ω → E) (b : OrthonormalBasis ι ℝ E)
    (n : ℕ) (x : Fin n → ι) : ℝ :=
  ∑ i, p i * powerCoord b n x (S i)

/-- Squared Hilbert distance of two moment tensors. -/
def momentDistanceSq (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis ι ℝ E) (n : ℕ) : ℝ :=
  ∑ x, (moment p S b n x - moment q T b n x) ^ 2

variable (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) (b : OrthonormalBasis ι ℝ E)

theorem hasSum_contraction :
    HasSum (fun n => contraction p q S T n / n.factorial) (overlap p q S T) := by
  unfold overlap contraction
  simp only [Finset.sum_div]
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  rw [Real.exp_eq_exp_ℝ]
  simpa only [mul_div_assoc] using
    (NormedSpace.expSeries_div_hasSum_exp ⟪S i, T j⟫).mul_left (p i * q j)

theorem sum_powerCoord_mul (v w : E) (n : ℕ) :
    (∑ x, powerCoord b n x v * powerCoord b n x w) = ⟪v, w⟫ ^ n := by
  rw [← b.sum_inner_mul_inner v w, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  simp only [powerCoord, Finset.prod_mul_distrib, real_inner_comm w]

theorem sum_moment_mul (n : ℕ) :
    (∑ x, moment p S b n x * moment q T b n x) = contraction p q S T n := by
  unfold moment contraction
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_powerCoord_mul b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem momentDistanceSq_nonneg (n : ℕ) : 0 ≤ momentDistanceSq p q S T b n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem momentDistanceSq_eq (n : ℕ) :
    momentDistanceSq p q S T b n =
      contraction p p S S n - 2 * contraction p q S T n + contraction q q T T n := by
  simp only [momentDistanceSq, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [sq, sum_moment_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density distance as a series with nonnegative terms, including
the mass discrepancy at order zero for unnormalized signals. -/
theorem hasSum_momentDistanceSq :
    HasSum (fun n => momentDistanceSq p q S T b n / n.factorial)
      (∫ y, (density p S y - density q T y) ^ 2 ∂stdGaussian E) := by
  rw [integral_density_sub_sq]
  refine (((hasSum_contraction p p S S).sub
    ((hasSum_contraction p q S T).mul_left 2)).add
      (hasSum_contraction q q T T)).congr_fun fun n => ?_
  rw [momentDistanceSq_eq, add_div, sub_div, mul_div_assoc]

theorem integral_density_sub_sq_eq_tsum :
    (∫ y, (density p S y - density q T y) ^ 2 ∂stdGaussian E) =
      ∑' n, momentDistanceSq p q S T b n / n.factorial :=
  (hasSum_momentDistanceSq p q S T b).tsum_eq.symm

end UniqueCFT.Observation.Mixture
end
