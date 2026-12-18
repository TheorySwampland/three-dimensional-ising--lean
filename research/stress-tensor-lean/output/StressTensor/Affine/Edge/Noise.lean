module

public import StressTensor.Affine.Translation.Block
public import UniqueCFT.Observation.ConcentrationWeighted

/-! A dimension bound for a block projection of white noise. Empty cells
are allowed. Each coefficient is a contraction, and convexity combines
the one-dimensional estimates without any independence assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Sharp
open StressTensor.Affine.Translation

variable {D : Finset Site} {κ : Type} [DecidableEq κ] (π : ↥D → κ)

def coefficient (k : κ) : StrongDual ℝ (Space D) :=
  LinearMap.toContinuousLinearMap
    (show Space D →ₗ[ℝ] ℝ from
      { toFun := coeff π k
        map_add' := by
          intro x y
          simp only [coeff, PiLp.add_apply, Finset.sum_add_distrib, add_div]
        map_smul' := by
          intro a x
          simp only [coeff, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum, mul_div_assoc] })

@[simp] theorem coefficient_apply (k : κ) (x : Space D) :
    coefficient π k x = coeff π k x := rfl

variable [Fintype κ]

theorem coefficient_norm (k : κ) : ‖coefficient π k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, coefficient_apply, Real.norm_eq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (block_norm_le π w) 2)
  rw [block_norm]
  exact Finset.single_le_sum (f := fun i => coeff π i w ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

theorem noise_square (K : ℝ) (hk : 4 * (Fintype.card κ : ℝ) ≤ K) :
    Integrable (fun w => Real.exp (‖block π w‖^2 / K)) (stdGaussian (Space D)) ∧
    (∫ w, Real.exp (‖block π w‖^2 / K) ∂stdGaussian (Space D)) ≤ Real.sqrt 2 := by
  have hc : 0 ≤ (Fintype.card κ : ℝ) := by positivity
  have hK : 0 ≤ K := (mul_nonneg (by norm_num) hc).trans hk
  have hs : K⁻¹ * (Fintype.card κ : ℝ) ≤ 1 / 4 := by
    rcases hK.eq_or_lt with he | hp
    · rw [← he, inv_zero, zero_mul]
      norm_num
    rw [← div_eq_inv_mul, div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 4)]
    linarith
  have h1 : 1 ≤ Real.sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  refine weighted_square_exp (w := fun _ : κ => 1) (m := fun k => coefficient π k)
    (c := K⁻¹) (fun _ => zero_le_one) h1 ?_ ?_
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
  · intro k
    have hb : K⁻¹ * (∑ _k : κ, (1 : ℝ)) * ‖coefficient π k‖ ^ 2 ≤ 1 / 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (coefficient_norm π k))).trans hs
    exact ⟨(Gaussian.exp_sq_dual_le _ hb).1, (Gaussian.exp_sq_dual_le _ hb).2⟩
  · have hb := (block π).continuous_of_finiteDimensional
    exact ((hb.norm.pow 2).div_const K).rexp.aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      simp only [coefficient_apply, block_norm, one_mul, div_eq_inv_mul, le_refl]

end StressTensor.Affine.Edge
end
