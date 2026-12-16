module

public import UniqueCFT.Analysis.Modular.Limit.Truncate
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
public import UniqueCFT.Analysis.Modular.Logarithm.Converse
public import UniqueCFT.Analysis.Modular.Logarithm.Exponential
import Mathlib.Tactic.Linarith

/-! The strong domain implies a finite first logarithmic moment.
Truncating the modular frequency gives a second moment bound with
no assertion about membership of the Tomita graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

theorem frequency_moment (S : StandardSubspace E) (x : E) (n : ℕ) :
    (∫ s, (frequency n * frequency n) s.val ∂spectral S x) = ‖generator S n x‖ ^ 2 := by
  have hf := (frequency_continuous n).continuousOn (s := Axis)
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (generator_selfAdjoint S n)).apply_clm
  rw [← re_inner_real_cfc S x (hf.mul hf)]
  change (⟪x, cfc (fun u => frequency n u * frequency n u) (transform S) x⟫_ℂ).re = _
  rw [cfc_mul _ _ _ (hf.mono (spectrum_transform S)) (hf.mono (spectrum_transform S)),
    mul_apply_eq_comp]
  change (⟪x,generator S n (generator S n x)⟫_ℂ).re = _
  rw [← hs]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem integrable_gap_of_derivative
    (h : HasDerivAt (fun t => motion S t x) y 0) :
    IntegrableOn (gap S x) (Ioi 0) := by
  have hi (n : ℕ) := spectral_integrable S x (frequency_continuous n).continuousOn
  apply integrable_gap_of_angular
  refine integrable_of_frequent_bound (l := atTop) (C := ‖x‖^2 + ‖y‖^2) hi
    (by apply Measurable.aestronglyMeasurable; unfold angular logRatio; fun_prop) ?_ ?_
  · filter_upwards [spectral_interior S x] with s hs
    exact tendsto_const_nhds.congr' ((frequency_eventually hs.1 hs.2).mono fun _ he => he.symm)
  · refine .of_forall fun n => ?_
    have hf := (frequency_continuous n).continuousOn (s := Axis)
    have hh := spectral_integrable S x (hf.mul hf)
    refine le_trans (integral_mono (hi n).norm ((integrable_const (1:ℝ)).add hh) ?_) ?_
    · intro s
      change ‖frequency n s.val‖ ≤ 1 + frequency n s.val * frequency n s.val
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (frequency n s.val + 1),
        sq_nonneg (frequency n s.val - 1)]
    · change (∫ s, 1 + (frequency n * frequency n) s.val ∂spectral S x) ≤ _
      rw [integral_add (integrable_const _) hh, frequency_moment, integral_const,
        smul_eq_mul, mul_one, spectral_mass]
      exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (generator_norm_le_derivative h n) 2) _

theorem energy_formula
    (h : HasDerivAt (fun t => motion S t x) (I • y) 0) :
    (⟪x,y⟫_ℂ).re = entropy S x / (2 * π) := by
  have hd := ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have he := hd.unique (hasDerivAt_motion S x (integrable_gap_of_derivative h))
  change ⟪x,I • y⟫_ℂ = _ at he
  rw [inner_smul_right] at he
  exact congrArg Complex.re (mul_left_cancel₀ Complex.I_ne_zero he)

end UniqueCFT.Modular.Logarithm
end
