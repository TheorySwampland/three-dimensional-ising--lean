module

public import StressTensor.Shear.Spectrum
public import UniqueCFT.Conformal.Radial.ShellSmooth
import Mathlib.Tactic.Ring

/-! The strict error on full real radii. The leading coordinate of an
interior observable is independent of the choice of its enclosing sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {x : Space μ} {F : Ambient μ}

theorem scaled_limit (h : Exclusion hμ hcf.1) (hx : Sector hμ x) :
    Tendsto (fun t : ℝ => exp (3*t) • S hcf.1 t x) atTop (𝓝 (component hcf.1 3 x)) := by
  obtain ⟨δ,hδ,hr⟩ := strict_remainder hcf h
  have ht : Tendsto (fun t : ℝ => exp (-(δ*t))*‖x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).mul_const ‖x‖
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h₀
  rw [dist_eq_norm]
  have hb := mul_le_mul_of_nonneg_left (hr t h₀ x hx) (exp_pos (3*t)).le
  rw [← Real.norm_of_nonneg (exp_pos (3*t)).le,← norm_smul,
    smul_sub,smul_smul,← Real.exp_add,show 3*t + -t * 3 = 0 by ring,
    Real.exp_zero,one_smul,Real.norm_of_nonneg (exp_pos (3*t)).le,← mul_assoc,
    ← Real.exp_add,show 3*t + -t*(3+δ) = -(δ*t) by ring] at hb
  exact hb

theorem exponential_ratio (hr : 0 < r) (hR : 0 < R) (d : ℝ) :
    exp (-(log R-log r)*d) = (r/R)^d := by
  rw [Real.rpow_def_of_pos (div_pos hr hR),Real.log_div hr.ne' hR.ne',neg_sub]

theorem exponential_cube (hr : 0 < r) (hR : 0 < R) :
    exp (-(log R-log r)*3) = (r/R)^3 := by
  rw [exponential_ratio hr hR]
  norm_cast

theorem shell_decay (h : Exclusion hμ hcf.1) (hr : 0 < r) (hb : r ≤ R)
    (hf : F ∈ localSpace μ (inside r)) (hs : LocalSector hμ F) :
    ‖shell hcf.1 R F‖ ≤ (r/R)^3 * ‖F‖ := by
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  have h₁ := decay hcf h ht (hs.on_shell hcf.1 r)
  rw [exponential_cube hr (hr.trans_le hb)] at h₁
  rw [shell_grow hμ hcf hr hb hf]
  exact h₁.trans (mul_le_mul_of_nonneg_left (shell_le _ _ _)
    (pow_nonneg (div_nonneg hr.le (hr.trans_le hb).le) _))

theorem shell_remainder (h : Exclusion hμ hcf.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ∀ F ∈ localSpace μ (inside r), LocalSector hμ F →
      ‖shell hcf.1 R F - (R^3)⁻¹ • coordinate hcf.1 3 r F‖ ≤
        (r/R)^(3+δ) * ‖F‖ := by
  obtain ⟨δ,hδ,he⟩ := strict_remainder hcf h
  refine ⟨δ,hδ,fun r R hr hb F hf hs => ?_⟩
  have hR := hr.trans_le hb
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  have h₁ := he _ ht _ (hs.on_shell hcf.1 r)
  rw [exponential_cube hr hR,exponential_ratio hr hR] at h₁
  rw [shell_grow hμ hcf hr hb hf,coordinate_apply,smul_smul,
    show (R^3)⁻¹*r^(3:ℝ) = (r/R)^3 by
      rw [show r^(3:ℝ) = r^3 by norm_cast,div_pow,div_eq_mul_inv,mul_comm]]
  exact h₁.trans (mul_le_mul_of_nonneg_left (shell_le _ _ _)
    (Real.rpow_pos_of_pos (div_pos hr hR) _).le)

end StressTensor.Shear
end
