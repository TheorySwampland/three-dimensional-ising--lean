module

public import UniqueCFT.Observation.Mixture
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Ring

/-! A finite-dimensional Gram factorization of the exponential overlap.
The positive semidefiniteness follows from the actual Gaussian law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Chaos

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype Ω]

def covariance (S : Ω → E) (i j : Ω) : ℝ := Real.exp ⟪S i, S j⟫

theorem gram_factor (S : Ω → E) :
    ∃ (m : ℕ) (v : Ω → Fin m → ℝ), ∀ i j, (∑ a, v i a * v j a) = covariance S i j := by
  let M := Matrix.of (covariance S)
  have hp : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, covariance]
      rw [real_inner_comm]
    · intro p
      have hi : 0 ≤ ∫ y, density p S y ^ 2 ∂stdGaussian E := integral_nonneg fun _ => sq_nonneg _
      rw [integral_density_sq] at hi
      refine hi.trans_eq ?_
      simp only [M, Matrix.mulVec, Matrix.of_apply, dotProduct, star_trivial,
        Finset.mul_sum, covariance, overlap]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨m, v, he⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  refine ⟨m, fun i a => v a i, fun i j => ?_⟩
  have hij := congrArg (fun N => N i j) he
  simpa only [M, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    star_trivial] using hij.symm

end StressTensor.Affine.Chaos
end
