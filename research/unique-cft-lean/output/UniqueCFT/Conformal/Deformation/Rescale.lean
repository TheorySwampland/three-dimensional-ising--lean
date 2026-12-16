module

public import UniqueCFT.Conformal.Deformation.PatchDerivative
public import UniqueCFT.Conformal.Probe.Interpolation.Basic

/-! A patch is viewed at unit scale. The spatial derivative is unchanged
by this conjugation. The displacement acquires one inverse power of the
patch width, and the magnetic value is simply composed with the chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation

/-- Input and output translations can be different, but are shared by
both endpoints of the comparison. -/
def scaledMap (w : ℝ) (x₀ y₀ : Point 2) (f : Point 2 → Point 2) (x : Point 2) : Point 2 :=
  w⁻¹ • (f (x₀ + w • x) - y₀)

/-- Under the common change of units the magnetic factor is evaluated
at the old coordinate. -/
def scaledWeight (w : ℝ) (x₀ : Point 2) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  f (x₀ + w • x)

variable {R w B Δ : ℝ} {b c z x x₀ y₀ : Point 2} {φ ψ : Point 2 → ℝ}
    {f g : Point 2 → Point 2}

theorem scaledMap_measurable (w : ℝ) (x₀ y₀ : Point 2) (hf : Measurable f) :
    Measurable (scaledMap w x₀ y₀ f) := by unfold scaledMap; fun_prop

theorem scaledWeight_measurable (w : ℝ) (x₀ : Point 2) (hφ : Measurable φ) :
    Measurable (scaledWeight w x₀ φ) := by unfold scaledWeight; fun_prop

theorem scaledMap_hasFDerivAt (hw : 0 < w) (hf : DifferentiableAt ℝ f (x₀ + w • x))
    (y₀ : Point 2) :
    HasFDerivAt (scaledMap w x₀ y₀ f) (fderiv ℝ f (x₀ + w • x)) x := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul w).const_add x₀
  have hd := (((hf.hasFDerivAt.comp x h).sub_const y₀).const_smul w⁻¹)
  apply hd.congr_fderiv
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, inv_smul_smul₀ hw.ne']

theorem scaledMap_sub (hw : 0 < w) (f g : Point 2 → Point 2) (x₀ y₀ x : Point 2) :
    ‖scaledMap w x₀ y₀ f x - scaledMap w x₀ y₀ g x‖ =
      ‖f (x₀ + w • x) - g (x₀ + w • x)‖ / w := by
  rw [scaledMap, scaledMap, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), div_eq_inv_mul]

theorem scaledMap_patch_sub_le (h : PatchScale R w B b c) (hx : ‖x₀ + w • x - z‖ ≤ R)
    (hφ : CutoffAt w B φ (x₀ + w • x)) (hψ : CutoffAt w B ψ (x₀ + w • x)) (y₀ : Point 2) :
    ‖scaledMap w x₀ y₀ (patchMap z b c φ) x -
      scaledMap w x₀ y₀ (patchMap z b c ψ) x‖ ≤ patchCost R w B b c := by
  rw [scaledMap_sub h.width]
  exact (div_le_div_of_nonneg_right (patchMap_sub_le h hx hφ hψ) h.width.le).trans
    h.displacement_le

theorem scaledWeight_patch_sub_le (h : PatchScale R w B b c) (hx : ‖x₀ + w • x - z‖ ≤ R)
    (hφ : CutoffAt w B φ (x₀ + w • x)) (hψ : CutoffAt w B ψ (x₀ + w • x))
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) :
    |scaledWeight w x₀ (patchWeight Δ z b c φ) x -
      scaledWeight w x₀ (patchWeight Δ z b c ψ) x| ≤ patchCost R w B b c := by
  apply (patchWeight_sub_le h hx hφ hψ hlo hhi).trans
  unfold patchCost
  have hr := mul_le_mul_of_nonneg_right h.rate_le (norm_nonneg (b - c))
  have hR := mul_nonneg h.radius_pos.le (norm_nonneg (b - c))
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr, hR]

/-- The straight interpolation certificate, with precisely the displacement
and derivative cost supplied by the accumulated cutoff. -/
theorem patch_interpolation (h : PatchScale R w B b c) {D : Set (Point 2)} (hD : Convex ℝ D)
    (hR : ∀ x ∈ D, ‖x₀ + w • x - z‖ ≤ R)
    (hφ : ∀ x ∈ D, CutoffAt w B φ (x₀ + w • x))
    (hψ : ∀ x ∈ D, CutoffAt w B ψ (x₀ + w • x))
    (hsmall : 300 * R * ‖b‖ + patchCost R w B b c ≤ 1 / 2) (y₀ : Point 2) :
    Probe.Interpolation D (scaledMap w x₀ y₀ (patchMap z b c φ))
      (scaledMap w x₀ y₀ (patchMap z b c ψ))
      (fun x => fderiv ℝ (patchMap z b c φ) (x₀ + w • x))
      (fun x => fderiv ℝ (patchMap z b c ψ) (x₀ + w • x)) (patchCost R w B b c) := by
  refine ⟨hD, h.cost_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => scaledMap_hasFDerivAt h.width
      ((patchMap_contDiffAt h (hR x hx) (hφ x hx)).differentiableAt one_ne_zero) y₀
  · exact fun x hx => scaledMap_hasFDerivAt h.width
      ((patchMap_contDiffAt h (hR x hx) (hψ x hx)).differentiableAt one_ne_zero) y₀
  · exact fun x hx => (patchMap_fderiv_id_le h (hR x hx) (hφ x hx)).trans hsmall
  · exact fun x hx => (patchMap_fderiv_id_le h (hR x hx) (hψ x hx)).trans hsmall
  · exact fun x hx => patchMap_fderiv_sub_le h (hR x hx) (hψ x hx) (hφ x hx)
  · exact fun x hx => scaledMap_patch_sub_le h (hR x hx) (hψ x hx) (hφ x hx) _

end UniqueCFT.Observation.Deformation
end
