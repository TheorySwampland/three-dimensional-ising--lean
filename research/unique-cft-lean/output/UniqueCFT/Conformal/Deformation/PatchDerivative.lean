module

public import UniqueCFT.Conformal.Deformation.Patch

/-! A change of two accumulated cutoffs costs their derivative difference
times the original displacement, plus the original derivative change.
These bounds are uniform in the number of patches already modified. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Tiling

variable {R w B Δ : ℝ} {b c x z : Point 2} {φ ψ : Point 2 → ℝ}

/-- The product rule in a norm suitable both for the spatial position
and for a real magnetic factor. -/
theorem blend_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point 2 → E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hφ : CutoffAt w B φ x) (hψ : CutoffAt w B ψ x) :
    ‖fderiv ℝ (f + φ • (g - f)) x - fderiv ℝ (f + ψ • (g - f)) x‖ ≤
      ‖fderiv ℝ f x - fderiv ℝ g x‖ + 2 * B / w * ‖f x - g x‖ := by
  have hd := hg.sub hf
  rw [← fderiv_sub (hf.add (hφ.differentiable.smul hd)) (hf.add (hψ.differentiable.smul hd)),
    add_sub_add_left_eq_sub, ← sub_smul, fderiv_smul (hφ.differentiable.sub hψ.differentiable) hd,
    fderiv_sub hg hf, fderiv_sub hφ.differentiable hψ.differentiable]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply, ContinuousLinearMap.norm_smulRight_apply,
    Pi.sub_apply, norm_sub_rev (g x), norm_sub_rev (fderiv ℝ g x)]
  apply add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hφ.sub_le hψ))
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  exact (add_le_add hφ.derivative hψ.derivative).trans_eq (by ring)

theorem PatchScale.rate_le (h : PatchScale R w B b c) : R ≤ B * R ^ 2 / w := by
  rw [le_div_iff₀ h.width]
  exact (mul_le_mul_of_nonneg_left h.width_le h.radius_pos.le).trans
    ((sq R).symm.le.trans (le_mul_of_one_le_left (sq_nonneg _) h.bound))

theorem PatchScale.displacement_le (h : PatchScale R w B b c) :
    70 * R ^ 2 * ‖b - c‖ / w ≤ patchCost R w B b c := by
  have hb : 70 ≤ 440 * B := by linarith [h.bound]
  rw [patchCost, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg R)) (norm_nonneg _))
    h.width.le

theorem patchMap_fderiv_sub_le (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (hψ : CutoffAt w B ψ x) :
    ‖fderiv ℝ (patchMap z b c φ) x - fderiv ℝ (patchMap z b c ψ) x‖ ≤
      patchCost R w B b c := by
  have hw := h.width
  have hB := h.bound_pos
  apply (blend_fderiv_sub_le (centered_hasFDerivAt hx h.first).differentiableAt
    (centered_hasFDerivAt hx h.last).differentiableAt hφ hψ).trans
  apply (add_le_add (centered_fderiv_sub_le hx h.first h.last)
    (mul_le_mul_of_nonneg_left (centered_map_sub_le hx h.first h.last) (by positivity))).trans
  have hr := mul_le_mul_of_nonneg_right h.rate_le (norm_nonneg (b - c))
  unfold patchCost
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

theorem patchMap_fderiv_id_le (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) :
    ‖fderiv ℝ (patchMap z b c φ) x - ContinuousLinearMap.id ℝ (Point 2)‖ ≤
      300 * R * ‖b‖ + patchCost R w B b c := by
  have hsub := patchMap_fderiv_sub_le h hx hφ (CutoffAt.zero h.width h.bound x)
  rw [show patchMap z b c (fun _ => 0) = centeredMap z b from funext fun _ => patchMap_zero rfl]
    at hsub
  rw [add_comm _ (patchCost R w B b c)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hsub (centered_fderiv_id_le hx h.first))

theorem patchWeight_fderiv_sub_le (h : PatchScale R w B b c) (hx : ‖x - z‖ ≤ R)
    (hφ : CutoffAt w B φ x) (hψ : CutoffAt w B ψ x) (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    ‖fderiv ℝ (patchWeight Δ z b c φ) x - fderiv ℝ (patchWeight Δ z b c ψ) x‖ ≤
      208 * B * R / w * ‖b - c‖ := by
  have hw := h.width
  have hB := h.bound_pos
  have hr := h.radius_pos
  apply (blend_fderiv_sub_le ((centered_contDiffAt_weight hx h.first Δ).differentiableAt one_ne_zero)
    ((centered_contDiffAt_weight hx h.last Δ).differentiableAt one_ne_zero) hφ hψ).trans
  rw [Real.norm_eq_abs]
  apply (add_le_add (centered_weight_fderiv_sub_le hx h.first h.last hlo hhi)
    (mul_le_mul_of_nonneg_left (centered_weight_sub_le hx h.first h.last hlo hhi)
      (by positivity))).trans
  have hratio : 1 ≤ B * R / w :=
    (one_le_div hw).mpr (h.width_le.trans (le_mul_of_one_le_left hr.le h.bound))
  simp only [div_eq_mul_inv] at hratio ⊢
  linarith only [mul_le_mul_of_nonneg_right hratio (norm_nonneg (b - c))]

end UniqueCFT.Observation.Deformation
end
