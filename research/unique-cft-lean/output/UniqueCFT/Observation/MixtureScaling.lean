module

public import UniqueCFT.Observation.MixtureConditionalMoment

/-! Exact scaling of each tensor order, allowing a larger observation
amplitude to control the tail at unit amplitude. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {Ω Ω' ι : Type*}
  [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem moment_smul (p : Ω → ℝ) (S : Ω → E) (b : OrthonormalBasis ι ℝ E)
    (n : ℕ) (t : ℝ) (x : Fin n → ι) :
    moment p (fun i => t • S i) b n x = t ^ n * moment p S b n x := by
  simp only [moment, powerCoord, real_inner_smul_left, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem momentDistanceSq_smul (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis ι ℝ E) (n : ℕ) (t : ℝ) :
    momentDistanceSq p q (fun i => t • S i) (fun j => t • T j) b n =
      (t ^ 2) ^ n * momentDistanceSq p q S T b n := by
  simp only [momentDistanceSq, moment_smul, ← mul_sub, mul_pow, ← pow_mul,
    Nat.mul_comm n 2, Finset.mul_sum]

theorem conditionalMomentDistanceSq_smul (ρ : Measure X)
    (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis ι ℝ E) (n : ℕ) (t : ℝ) :
    conditionalMomentDistanceSq ρ p q (fun i => t • S i) (fun j => t • T j) b n =
      (t ^ 2) ^ n * conditionalMomentDistanceSq ρ p q S T b n := by
  simp only [conditionalMomentDistanceSq, momentDistanceSq_smul, integral_const_mul]

end UniqueCFT.Observation.Mixture
end
