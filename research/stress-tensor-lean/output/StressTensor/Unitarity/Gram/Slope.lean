module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The order-r² coefficient of a centered insertion pairing is the
inner product of the two first derivatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity.Gram

open Filter Real
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar function records the pairing at squared separation.
The vector-valued curves themselves are differentiated at ordinary scale. -/
theorem pairing_slope {f g : ℝ → E} {u v : E} {F : ℝ → ℝ} {L : ℝ}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) (hF : HasDerivAt F L 0)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⟪f r - f 0, g r - g 0⟫ = F (r ^ 2) - F 0) :
    ⟪u, v⟫ = L := by
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (a := (0 : ℝ)) tendsto_id).pow 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sq_pos_of_pos hr
  refine tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto_slope_zero_right.inner (𝕜 := ℝ) hg.tendsto_slope_zero_right)
    (hF.tendsto_slope_zero_right.comp hsq) ?_
  filter_upwards [h] with r hr
  simp only [Function.comp_apply, zero_add, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul, hr]
  ring

theorem radial_derivative (d c : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 - t) ^ 2) ^ (-d) * c) (2 * d * c) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).fun_pow 2).rpow_const
    (p := -d) (Or.inl (by norm_num))
  convert h.mul_const c using 1
  norm_num

/-- The scalar transverse weight contributes zero first derivative.
Only the infinitesimal turn remains, parametrized by its half-angle. -/
theorem turn_derivative (d : ℝ) (u : E) {f : ℝ → E} {X : E}
    (hX : HasDerivAt f ((2 : ℝ) • X) 0) :
    HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-d) * ⟪u, f (arctan t)⟫)
      (2 * ⟪u, X⟫) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-d)) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add 1).rpow_const
      (p := -d) (Or.inl (by norm_num))
  have h₂ : HasDerivAt (fun t => f (arctan t)) ((2 : ℝ) • X) 0 := by
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), add_zero, div_one, one_smul]
      using hX.scomp_of_eq 0 (hasDerivAt_arctan 0) arctan_zero.symm
  simpa only [inner_zero_left, add_zero, real_inner_smul_right, zero_mul, zero_add,
    zero_pow (by decide : 2 ≠ 0), Real.one_rpow, one_mul] using
    h₁.fun_mul ((hasDerivAt_const (0 : ℝ) u).inner ℝ h₂)

end StressTensor.Unitarity.Gram
end
