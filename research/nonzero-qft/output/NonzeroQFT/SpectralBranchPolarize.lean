module

public import NonzeroQFT.SpectralBranch
public import NonzeroQFT.SpectralPacketMatrixMeasure

/-! Positive energy measures of quadratic forms give uniformly bounded entrywise branches. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory NonzeroQFT Set

private theorem sum_norm_packetPolarizationVector {G : Type*} [Fintype G] [DecidableEq G]
    (g h : G) (k : Fin 4) : ∑ i, ‖packetPolarizationVector g h k i‖ ≤ 2 := by
  let e (j : G) : G → ℂ := Pi.single j 1
  have hsingle (j : G) : (∑ i, ‖e j i‖) = 1 := by
    rw [Fintype.sum_eq_single j]
    · simp [e]
    · intro i hi
      simp [e, Pi.single_eq_of_ne hi]
  have hphase (a : ℂ) (ha : ‖a‖ = 1) : ∑ i, ‖(e g + a • e h) i‖ ≤ 2 := by
    calc
      _ ≤ ∑ i, (‖e g i‖ + ‖e h i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Pi.add_apply, Pi.smul_apply, norm_smul, ha, one_mul] using
          norm_add_le (e g i) (a • e h i)
      _ = _ := by rw [Finset.sum_add_distrib, hsingle g, hsingle h, one_add_one_eq_two]
  fin_cases k
  · simpa [e, packetPolarizationVector] using hphase 1 norm_one
  · simpa [e, packetPolarizationVector, sub_eq_add_neg] using hphase (-1) (by simp)
  · simpa [e, packetPolarizationVector] using hphase Complex.I Complex.norm_I
  · simpa [e, packetPolarizationVector, sub_eq_add_neg] using hphase (-Complex.I) (by simp)

private theorem sum_norm_packetPolarizationCoeff : ∑ k, ‖packetPolarizationCoeff k‖ = 1 := by
  norm_num [Fin.sum_univ_succ, packetPolarizationCoeff, norm_div]

private theorem norm_matrixQuadratic_le {G : Type*} [Fintype G] (M : G → G → ℂ)
    (b : G → ℂ) {B : ℝ} (hB : ∀ i j, ‖M i j‖ ≤ B) :
    ‖∑ i, ∑ j, star (b i) * b j * M i j‖ ≤ (∑ i, ‖b i‖)^2 * B := by
  calc
    _ ≤ ∑ i, ∑ j, ‖b i‖ * ‖b j‖ * B := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hB i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
      congr 1
      rw [Finset.sum_mul]

/-- Four positive energy measures represent each entry of a finite matrix whose quadratic
forms admit positive Laplace representations. The entrywise bound at time zero controls
the weighted masses uniformly in the parameter. -/
theorem exists_spectralBranchPolarizedMeasures {P G : Type*} [Fintype G] [DecidableEq G]
    {H : P → ℝ → G → G → ℂ} {m B : ℝ}
    (hE : ∀ p (b : G → ℂ), ∃ ρ : FiniteMeasure ℝ, (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧
      ∀ t : ℝ, 0 ≤ t → (∑ i, ∑ j, star (b i) * b j * H p t i j) = spectralBranchLaplace ρ t)
    (hB : ∀ p i j, ‖H p 0 i j‖ ≤ B) :
    ∃ μ : P → G → G → Fin 4 → FiniteMeasure ℝ,
      (∀ p i j k, ∀ᵐ E ∂(μ p i j k).toMeasure, m ≤ E) ∧
      (∀ p t, 0 ≤ t → ∀ i j, H p t i j =
        ∑ k, packetPolarizationCoeff k * spectralBranchLaplace (μ p i j k) t) ∧
      (∀ p i j, spectralBranchMass packetPolarizationCoeff (μ p i j) ≤ 4 * B) := by
  choose ρ hρ hLaplace using hE
  let μ p i j k := ρ p (packetPolarizationVector i j k)
  refine ⟨μ, fun p i j k => hρ p _, ?_, ?_⟩
  · intro p t ht i j
    simp_rw [μ, ← hLaplace p _ t ht]
    exact (matrixQuadratic_polarization (H p t) i j).symm
  · intro p i j
    have hB₀ := (norm_nonneg (H p 0 i i)).trans (hB p i i)
    have hm (k : Fin 4) : (μ p i j k).toMeasure.real univ ≤ 4 * B := by
      have hzero : ‖spectralBranchLaplace (μ p i j k) 0‖ =
          (μ p i j k).toMeasure.real univ := by
        simp [spectralBranchLaplace_eq_real]
      rw [← hzero]
      change ‖spectralBranchLaplace (ρ p (packetPolarizationVector i j k)) 0‖ ≤ 4 * B
      rw [← hLaplace p _ 0 le_rfl]
      refine (norm_matrixQuadratic_le (H p 0) _ (hB p)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hB₀
      calc
        _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (sum_norm_packetPolarizationVector i j k) 2
        _ = 4 := by norm_num
    calc
      spectralBranchMass packetPolarizationCoeff (μ p i j) ≤
          ∑ k, ‖packetPolarizationCoeff k‖ * (4 * B) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hm k) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, sum_norm_packetPolarizationCoeff, one_mul]

end ConstructiveQFT.Model.Ising3D.ScalingLimit

end
