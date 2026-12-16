module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairwise contraction bounds the weighted variance of a finite cloud.
The same identity accounts for the entire gain supplied by relaxing a
one-sided velocity bound before adding one more point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {p : ι → ℝ} {D : ℝ}

private theorem moment (hp : (∑ i, p i) = 1) (x : ι → E) (z : E) :
    (∑ i, p i * ‖z-x i‖^2) = ‖z‖^2 - 2*⟪z,∑ i, p i • x i⟫ + ∑ i,p i*‖x i‖^2 := by
  simp only [norm_sub_sq_real,inner_sum,real_inner_smul_right,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib,← sum_mul,hp,one_mul]
  rw [mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

theorem variance (hp : (∑ i, p i) = 1) (x : ι → E) (z : E) :
    (∑ i,p i * ‖z-x i‖^2) = ‖z-∑ i,p i • x i‖^2 +
      ∑ i,p i*‖x i-∑ j,p j • x j‖^2 := by
  rw [show (∑ i,p i*‖x i-∑ j,p j • x j‖^2) = ∑ i,p i*‖(∑ j,p j • x j)-x i‖^2 from
    sum_congr rfl fun i _ => by rw [norm_sub_rev]]
  rw [moment hp,moment hp,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

private theorem dispersion (hp : (∑ i, p i) = 1) (x : ι → E) :
    (∑ i,p i * (∑ j,p j*‖x i-x j‖^2)) = 2*(∑ i,p i*‖x i-∑ j,p j • x j‖^2) := by
  simp only [variance hp x,mul_add,sum_add_distrib,← sum_mul,hp,one_mul,two_mul]

theorem variance_lip (hp : (∑ i, p i) = 1) (hn : ∀ i, 0 ≤ p i)
    {x b : ι → E} (hd : 0 ≤ D) (h : ∀ i j, ‖b i-b j‖ ≤ D*‖x i-x j‖) :
    (∑ i,p i*‖b i-∑ j,p j • b j‖^2) ≤ D^2*(∑ i,p i*‖x i-∑ j,p j • x j‖^2) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 from zero_lt_two)
  rw [mul_left_comm 2,← dispersion hp,← dispersion hp,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (D^2)]
  apply mul_le_mul_of_nonneg_left _ (hn i)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (D^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mpr (h i j)) (hn j)

end UniqueCFT.Rigidity.Velocity.Increment
end
