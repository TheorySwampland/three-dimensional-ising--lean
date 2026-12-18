module

public import StressTensor.Affine.Norm.Scalar.Basic
public import StressTensor.Affine.Norm.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar perturbation multiplies each tensor coordinate by the
sum of the modulation values in its slots. This is exact even for
repeated lattice sites. A fixed amplification pays for that extra sum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open MeasureTheory UniqueCFT.Observation.Mixture
open ProbabilityTheory (stdGaussian)

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
  (p : Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I) (γ : I → ℝ)

omit [Fintype I] in
theorem modulation (hV : ∀ i k, V i k = γ k * S i k) (n : ℕ) (t : Fin n → I) :
    tangentMoment p S V n t = (∑ j, γ (t j)) * tensor p S n t := by
  rw [tangentMoment, tensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Finset.sum_mul]
  refine congrArg (p i * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [hV, mul_assoc, mul_comm (S i _), Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem amplified_tensor (n : ℕ) :
    ((8 : ℝ)^n)^2 * (∑ t : Fin n → I, tensor p S n t ^ 2) ≤
      (∫ y, density p (fun i => (8 : ℝ) • S i) y ^ 2 ∂stdGaussian (EuclideanSpace ℝ I)) *
        n.factorial := by
  let T := fun i => (8 : ℝ) • S i
  have ht (k : ℕ) : contraction p p T T k =
      ((8 : ℝ)^k)^2 * (∑ t : Fin k → I, tensor p S k t ^ 2) := by
    rw [← sum_moment_mul _ _ _ _ (EuclideanSpace.basisFun I ℝ)]
    simp only [T, tensor_amplified, ← sq, mul_pow, ← Finset.mul_sum]
  have h := (hasSum_contraction p p T T).summable.le_tsum n
    (fun k _ => by rw [ht]; positivity)
  rw [(hasSum_contraction p p T T).tsum_eq, ht, div_le_iff₀ (by positivity)] at h
  rw [integral_density_sq]
  exact h

theorem sum_le {H : ℝ} (hV : ∀ i k, V i k = γ k * S i k)
    (hγ : ∀ i, |γ i| ≤ H) (hH : 0 ≤ H) (n : ℕ) :
    (∑ t : Fin n → I, tangentMoment p S V n t ^ 2) ≤
      H^2 * n.factorial * (1/16 : ℝ)^n *
        ∫ y, density p (fun i => (8 : ℝ) • S i) y ^ 2 ∂stdGaussian (EuclideanSpace ℝ I) := by
  have h (t : Fin n → I) : |∑ j, γ (t j)| ≤ (2 : ℝ)^n * H := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hγ (t j))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.lt_two_pow_self.le) hH
  calc
    _ ≤ ((2 : ℝ)^n * H)^2 * ∑ t : Fin n → I, tensor p S n t ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [modulation p S V γ hV, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((h t).trans (le_abs_self _))) (sq_nonneg _)
    _ = H^2 * (1/16 : ℝ)^n *
        (((8 : ℝ)^n)^2 * (∑ t : Fin n → I, tensor p S n t ^ 2)) := by
      have he : ((2:ℝ)^n)^2 = (1/16:ℝ)^n * ((8:ℝ)^n)^2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul, ← mul_pow]
        norm_num
      rw [mul_pow, he]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (amplified_tensor p S n)
      (show 0 ≤ H^2 * (1/16:ℝ)^n by positivity)).trans_eq (by ring)

end StressTensor.Affine.Norm.Scalar
end
