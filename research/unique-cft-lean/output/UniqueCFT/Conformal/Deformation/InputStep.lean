module

public import UniqueCFT.Conformal.Deformation.StageGrid
public import UniqueCFT.Conformal.Deformation.PatchImage
import Mathlib.Tactic.Linarith

/-!
Model the true input by the stationary step at its own parameter.
The unshifted and either of the endpoint inputs inherit the same
quantitative smallness as the comparison step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Sampling


variable {R w B : ℝ} {z b c x₀ a : Point 2} {φ ψ : Point 2 → ℝ}

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

theorem input_small (ha : ‖a‖ ≤ max ‖b‖ ‖c‖) : 300 * R * ‖a‖ < 1 / 2 := by
  have hc : ‖a‖ ≤ ‖b‖ + ‖b - c‖ := by
    apply ha.trans
    refine max_le (le_add_of_nonneg_right (norm_nonneg _)) ?_
    rw [add_comm ‖b‖, norm_sub_rev b c]
    exact norm_le_norm_sub_add c b
  have hR := h.scale.radius_pos
  have h₁ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 300 * R)
  have h₂ := mul_le_mul_of_nonneg_right h.scale.rate_le (norm_nonneg (b - c))
  have h₃ := h.small
  unfold patchCost at h₃
  simp only [div_eq_mul_inv] at h₂ h₃
  linarith only [h₁, h₂, h₃, mul_nonneg hR.le (norm_nonneg (b - c))]

theorem input_step (ha : ‖a‖ ≤ max ‖b‖ ‖c‖) :
    PatchStep R w B z a a x₀ 0 0 := by
  have hs := h.input_small ha
  have hu : ‖a‖ * R ≤ 1 / 16 := by linarith only [hs]
  refine ⟨⟨h.scale.width, h.scale.width_le, h.scale.bound, hu, hu⟩, h.domain,
    fun x _ => CutoffAt.zero h.scale.width h.scale.bound x,
    fun x _ => CutoffAt.zero h.scale.width h.scale.bound x,
    measurable_zero, measurable_zero, fun _ _ => rfl, ?_⟩
  simpa only [patchCost, sub_self, norm_zero, mul_zero, add_zero] using hs

theorem zero_input : PatchStep R w B z 0 0 x₀ 0 0 :=
  h.input_step (by rw [norm_zero]; exact (norm_nonneg _).trans (le_max_left _ _))

theorem last_input : PatchStep R w B z c c x₀ 0 0 :=
  h.input_step (le_max_right _ _)

end PatchStep

theorem RegularStage.constant (h : RegularStage R z a a φ) : RegularStage R z a a 0 := by
  intro x hx
  have hd := h x hx
  have he : patchMap z a a 0 = patchMap z a a φ := by
    funext y
    simp [patchMap]
  have hw (Δ : ℝ) : patchWeight Δ z a a 0 = patchWeight Δ z a a φ := by
    funext y
    simp [patchWeight]
  refine ⟨he.symm ▸ hd.smooth, ?_, ?_, ?_⟩
  · rw [he]
    exact hd.derivative
  · intro Δ
    rw [hw]
    exact hd.magnetic Δ
  · intro Δ hΔ hΔ'
    rw [hw]
    exact hd.weight hΔ hΔ'

end UniqueCFT.Observation.Deformation
end
