module

public import StressTensor.Mirror.Parameter
public import StressTensor.Shear.CubeLine

/-!
# Consequences of the continuum shear line at a fixed ratio

Both outputs are predicted in the same ambient L² space. Rescaling
the common direction gives a unit vector. Comparing the same coefficient
at B and B² provides the strict gain needed for lattice propagation.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open MeasureTheory QFTModel.Ising3D QFTInfra.Foundation
open KernelScale (space)
open Shear (CubeLine cube)

variable {μ : FieldLaw} {P : Lp ℝ 2 μ.toMeasure → Prop}
    {B κ δ : ℝ} {x y : Lp ℝ 2 μ.toMeasure}

/-- Inputs for the unit shell are in the open cube of radius two. -/
structure InsideTwo (P : Lp ℝ 2 μ.toMeasure → Prop) (x : Lp ℝ 2 μ.toMeasure) : Prop where
  norm : ‖x‖ ≤ 1
  localX : x ∈ space μ (Metric.ball (0 : Point 2) 2)
  symmetry : P x

theorem pair_of_cube (h : CubeLine P δ) (hb : 4 ≤ B)
    (hx : InsideTwo P x) (hy : InsideTwo P y) :
    PairApprox (cube B x) (cube B y) 1 1 (leading B) (remainder B δ) := by
  obtain ⟨w, hw, hline⟩ := h
  have hp : 0 < B := by linarith
  have hb₃ : 0 < B ^ 3 := by positivity
  have ha : 2 * (2 : ℝ) ≤ B := by linarith
  obtain ⟨c, hc, hc'⟩ := hline 2 two_pos x hx.localX hx.symmetry
  obtain ⟨d, _, hd'⟩ := hline 2 two_pos y hy.localX hy.symmetry
  refine ⟨(B^3) • w B, c / B^3, d / B^3, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb₃]
    exact (mul_le_mul_of_nonneg_left (hw B hp).2 hb₃.le).trans_eq (mul_inv_cancel₀ hb₃.ne')
  · rw [abs_div, abs_of_pos hb₃, leading, mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith only [hc, hx.norm]) hb₃.le
  · rw [smul_smul, div_mul_cancel₀ _ hb₃.ne']
    have h₁ := hc' B ha
    norm_num only [show (2:ℝ)*2=4 by norm_num] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left hx.norm (remainder_nonneg hp δ))
  · rw [smul_smul, div_mul_cancel₀ _ hb₃.ne']
    have h₂ := hd' B ha
    norm_num only [show (2:ℝ)*2=4 by norm_num] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left hy.norm (remainder_nonneg hp δ))

private theorem two_scale_lower (h : CubeLine P δ) (hd : 0 ≤ δ) (hb : 4 ≤ B)
    (hx : InsideTwo P x) :
    ‖cube B x‖ ≤ 9 * remainder B δ + 8 * B^3 * ‖cube (B*B) x‖ := by
  obtain ⟨w, hw, hline⟩ := h
  have hp : 0 < B := by linarith
  have hb₃ : 0 < B ^ 3 := by positivity
  obtain ⟨c, _, hc⟩ := hline 2 two_pos x hx.localX hx.symmetry
  have hbound (R : ℝ) (hr : 4 ≤ R) : ‖cube R x - c • w R‖ ≤ remainder R δ := by
    have h₀ := hc R (by linarith)
    rw [show (2:ℝ)*2=4 by norm_num] at h₀
    exact h₀.trans (mul_le_of_le_one_right (remainder_nonneg (by linarith) _) hx.norm)
  have hi : ‖cube B x‖ ≤ remainder B δ + |c| * (B^3)⁻¹ := by
    refine (norm_le_norm_sub_add (cube B x) (c • w B)).trans (add_le_add (hbound B hb) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw B hp).2 (abs_nonneg _)
  have ho : |c| * ((2*(B*B))^3)⁻¹ ≤ remainder (B*B) δ + ‖cube (B*B) x‖ := by
    refine (mul_le_mul_of_nonneg_left (hw (B*B) (by positivity)).1 (abs_nonneg c)).trans ?_
    rw [← Real.norm_eq_abs, ← norm_smul]
    refine (norm_le_norm_sub_add _ (cube (B*B) x)).trans ?_
    rw [norm_sub_rev]
    exact add_le_add (hbound _ (by nlinarith)) le_rfl
  have h₁ := mul_le_mul_of_nonneg_left ho (show 0 ≤ 8 * B^3 by positivity)
  rw [show 8 * B^3 * (|c| * ((2*(B*B))^3)⁻¹) = |c| * (B^3)⁻¹ by field_simp; ring] at h₁
  have h₂ := remainder_double (by linarith : 1 ≤ B) hd
  linarith only [hi, h₁, h₂]

theorem improved_retention (h : CubeLine P δ) (hpar : Admissible B κ δ)
    (hx : InsideTwo P x) (hgood : threshold B κ ≤ ‖cube B x‖) :
    2 * threshold B κ * ‖cube B x‖ < ‖cube (B*B) x‖ := by
  have hb : 0 < B := by linarith only [hpar.large]
  have hp : 0 < 8 * B^3 := by positivity
  have e := two_scale_lower h hpar.gain.le hpar.large hx
  have hsmall := mul_le_mul_of_nonneg_right hpar.small.le (norm_nonneg (cube B x))
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [show 8 * B^3 * (2 * threshold B κ * ‖cube B x‖) =
    16 * κ * ‖cube B x‖ by unfold threshold; field_simp; ring]
  linarith only [hsmall, hpar.error, hgood, e, norm_nonneg (cube B x)]

end StressTensor.Mirror
end
