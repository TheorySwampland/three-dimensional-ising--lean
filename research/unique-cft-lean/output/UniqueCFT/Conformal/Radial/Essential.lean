module

public import UniqueCFT.Conformal.Radial.Compact
public import UniqueCFT.Conformal.Radial.Mode
import Mathlib.Tactic.Linarith

/-! Bounded representatives of sphere states and the effect of positive
time. Constants in the bounds are uniform on an entire radial level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d t A B : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {x y : Space μ}

def Essential (x : Space μ) (A : ℝ) : Prop := ∀ᵐ ω ∂μ.toMeasure, |x.val ω| ≤ A

theorem Essential.mono (h : Essential x A) (hab : A ≤ B) : Essential x B :=
  Eventually.mono h fun _ hw => hw.trans hab

theorem Essential.norm_le (h : Essential x A) (ha : 0 ≤ A) : ‖x‖ ≤ A := by
  have hh : ∀ᵐ ω ∂μ.toMeasure, ‖x.val ω‖ ≤ A := by simpa only [Essential,Real.norm_eq_abs] using h
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound ha hh

theorem Essential.sub (hx : Essential x A) (hy : Essential y B) : Essential (x-y) (A+B) := by
  unfold Essential at *
  filter_upwards [hx,hy,Lp.coeFn_sub x.val y.val] with ω hu hv he
  change |(x.val-y.val) ω| ≤ A+B
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hu hv)

theorem Essential.smul (h : Essential x A) {b : ℝ} (hb : 0 ≤ b) : Essential (b • x) (b*A) := by
  unfold Essential at *
  filter_upwards [h,Lp.coeFn_smul b x.val] with ω hu he
  change |(b • x.val) ω| ≤ b*A
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left hu hb

theorem Essential.unsmul {b : ℝ} (hb : 0 < b) (h : Essential (b • x) A) :
    Essential x (b⁻¹*A) := by
  have he := h.smul (inv_pos.mpr hb).le
  rwa [inv_smul_smul₀ hb.ne'] at he

include hμ in
theorem mode_bound (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space μ, Mode hs d w → Essential w (C*‖w‖) := by
  obtain ⟨C,hC,h⟩ := S_bound hμ hs one_pos
  refine ⟨(exp (-1*d))⁻¹*C,mul_pos (inv_pos.mpr (exp_pos _)) hC,fun w hw => ?_⟩
  have hs' : Essential (S hs 1 w) (C*‖w‖) := h w
  rw [hw _ zero_le_one] at hs'
  rw [mul_assoc]
  exact Essential.unsmul (exp_pos _) hs'

end UniqueCFT.Radial
end
