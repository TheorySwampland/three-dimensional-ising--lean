module

public import StressTensor.Affine.Chaos.Kernel
public import StressTensor.Affine.Chaos.Tetrahedron
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum

/-! Sharp Gaussian L²-to-L⁴ comparison for arbitrary finite signed
linear combinations of Cameron-Martin densities. No cardinality,
dimension, signal-size or positivity hypothesis enters the constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Chaos

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype Ω] [Fintype Ω']

theorem density_fourth (p : Ω → ℝ) (S : Ω → E) :
    Integrable (fun y => (density p S y)^4) (stdGaussian E) ∧
      (∫ y, (density p S y)^4 ∂stdGaussian E) ≤
        (∫ y, (density p (fun i => Real.sqrt 3 • S i) y)^2 ∂stdGaussian E)^2 := by
  let w (ij : Ω × Ω) := p ij.1 * p ij.2 * covariance S ij.1 ij.2
  let U (ij : Ω × Ω) := S ij.1 + S ij.2
  have h2 (y : E) : (density p S y)^2 = density w U y := by
    rw [sq, ← weightedPair_one, weightedPair_eq_density]
    simp only [w, U, covariance, mul_one]
  have h4 (y : E) : (density p S y)^4 = (density w U y)^2 := by rw [← h2]; ring
  simp_rw [h4]
  refine ⟨integrable_density_sq w U, ?_⟩
  have he : overlap w w U U = ∑ ij, ∑ kl, tetra p (covariance S) ij kl := by
    unfold overlap
    refine Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun kl _ => ?_
    simp only [w, U, tetra, covariance, inner_add_left, inner_add_right, Real.exp_add]
    ring
  have hs : overlap p p (fun i => Real.sqrt 3 • S i) (fun i => Real.sqrt 3 • S i) =
      ∑ i, ∑ j, p i * p j * covariance S i j ^ 3 := by
    unfold overlap
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3), ← Real.exp_natCast_mul]
    norm_num
  obtain ⟨_, _, hv⟩ := gram_factor S
  rw [integral_density_sq, integral_density_sq, he, hs]
  exact tetra_bound p hv

theorem density_difference_fourth (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) :
    Integrable (fun y => (density p S y - density q T y)^4) (stdGaussian E) ∧
      (∫ y, (density p S y - density q T y)^4 ∂stdGaussian E) ≤
        (∫ y, (density p (fun i => Real.sqrt 3 • S i) y -
          density q (fun i => Real.sqrt 3 • T i) y)^2 ∂stdGaussian E)^2 := by
  let w := Sum.elim p (fun i => -q i)
  let U := Sum.elim S T
  have hd (y : E) : density w U y = density p S y - density q T y := by
    simp [density, w, U, Fintype.sum_sum_type, sub_eq_add_neg]
  have hs (y : E) : density w (fun i => Real.sqrt 3 • U i) y =
      density p (fun i => Real.sqrt 3 • S i) y - density q (fun i => Real.sqrt 3 • T i) y := by
    simp [density, w, U, Fintype.sum_sum_type, sub_eq_add_neg]
  simpa only [hd, hs] using density_fourth w U

end StressTensor.Affine.Chaos
end
