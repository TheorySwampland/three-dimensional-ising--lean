module

public import StressTensor.Affine.Amplified.Block

/-! The exact projection inequality for replica overlaps. It follows from
the nonnegative squared distance between the two Gaussian mixture densities
and holds even for signed coefficients in the finite table. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open MeasureTheory ProbabilityTheory QFTModel.Ising3D UniqueCFT.Observation.Mixture
open StressTensor.Affine.Translation (block block_adjoint block_idem)
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ] {Ω : Type*} [Fintype Ω]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem overlap_block_le (π : ↥D → κ) (f : Space D → V)
    (hf : ∀ x y, ⟪f x, f y⟫ = ⟪block π x, block π y⟫)
    (p : Ω → ℝ) (S : Ω → Space D) {C : ℝ} (hC : 0 ≤ C) :
    (∑ i, ∑ j, p i * p j * Real.exp (C * ⟪f (S i), f (S j)⟫)) ≤
      ∑ i, ∑ j, p i * p j * Real.exp (C * ⟪S i, S j⟫) := by
  let A (i : Ω) := Real.sqrt C • S i
  let L (i : Ω) := Real.sqrt C • block π (S i)
  have he : overlap p p L A = overlap p p L L := by
    simp only [overlap, A, L, real_inner_smul_left, real_inner_smul_right,
      block_adjoint, block_idem]
  have hpos : 0 ≤ ∫ y, (density p L y - density p A y) ^ 2 ∂stdGaussian (Space D) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [integral_density_sub_sq, he] at hpos
  have hh : overlap p p L L ≤ overlap p p A A := by linarith only [hpos]
  simpa only [overlap, A, L, hf, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt hC] using hh

end StressTensor.Affine.Amplified
end
