module

public import StressTensor.Shear.Shell
public import StressTensor.KernelScale.Basic

/-! Conditional expectation outside a round ball is computed by the
common sphere record. This identifies the physical L² norm of predictions
without requiring pointwise versions of conditional expectations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial Submodule KernelScale
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {F G : Ambient μ}

/-- The exterior record of a reading, in its physical units. -/
def predict (R : ℝ) : Ambient μ →L[ℝ] Ambient μ :=
  (space μ (outside R)).starProjection

theorem predict_inner (F : Ambient μ) (hG : G ∈ localSpace μ (outside R)) :
    ⟪predict R F,G⟫ = ⟪F,G⟫ := by
  change G ∈ space μ (outside R) at hG
  rw [predict,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hG]

theorem predict_eq_of_pair (h : ∀ y ∈ localSpace μ (outside R), ⟪F,y⟫ = ⟪G,y⟫) :
    predict R F = predict R G := by
  apply ext_inner_right ℝ
  intro y
  rw [predict,inner_starProjection_left_eq_right,inner_starProjection_left_eq_right]
  exact h _ ((space μ (outside R)).starProjection_apply_mem _)

theorem predict_norm_le (R : ℝ) (F : Ambient μ) : ‖predict R F‖ ≤ ‖F‖ :=
  (space μ (outside R)).norm_starProjection_apply_le _

include hμ in
theorem predict_eq (hR : 0 < R) (hF : F ∈ localSpace μ (inside R)) :
    predict R F = move hcf.1 (-log R) (shell hcf.1 R F).val := by
  rw [← shell_project hμ hcf.1 hR]
  have hF' : F ∈ localSpace μ (insideAt 0 R) := by rwa [insideAt_zero]
  have hP := sphereAt_outside μ 0 R ((sphereAt μ 0 R).starProjection_apply_mem F)
  rw [outsideAt_zero] at hP
  refine eq_starProjection_of_mem_of_inner_eq_zero hP ?_
  intro y hy
  have hy' : y ∈ localSpace μ (outsideAt 0 R) := by rw [outsideAt_zero]; exact hy
  rw [inner_sub_left,separation_at hμ hcf 0 hR F hF' y hy',
    ← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr
      ((sphereAt μ 0 R).starProjection_apply_mem F),sub_self]

include hμ in
theorem predict_norm (hR : 0 < R) (hF : F ∈ localSpace μ (inside R)) :
    ‖predict R F‖ = ‖shell hcf.1 R F‖ := by
  rw [predict_eq hμ hcf hR hF,LinearIsometry.norm_map]
  rfl

theorem inside_mono (hb : r ≤ R) (hF : F ∈ localSpace μ (inside r)) :
    F ∈ localSpace μ (inside R) :=
  localSpace_mono μ (fun _ hx => lt_of_lt_of_le hx hb) hF

variable {hμ}

theorem predict_decay (h : Exclusion hμ hcf.1)
    (hr : 0 < r) (hb : r ≤ R) (hF : F ∈ localSpace μ (inside r)) (hξ : LocalSector hμ F) :
    ‖predict R F‖ ≤ (r/R)^3 * ‖F‖ := by
  rw [predict_norm hμ hcf (hr.trans_le hb) (inside_mono hb hF)]
  exact shell_decay hcf h hr hb hF hξ

/-- Place a unit-sphere direction at radius R with the canonical stress power. -/
def profile (u : Space μ) (R : ℝ) : Ambient μ :=
  (R^3)⁻¹ • move hs (-log R) u.val

theorem profile_norm (u : Space μ) (hR : 0 < R) :
    ‖profile hs u R‖ = (R^3)⁻¹ * ‖u‖ := by
  rw [profile,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hR _)),
    LinearIsometry.norm_map]
  rfl

theorem predict_remainder (h : Exclusion hμ hcf.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ∀ F ∈ localSpace μ (inside r), LocalSector hμ F →
      ‖predict R F - profile hcf.1 (coordinate hcf.1 3 r F) R‖ ≤ (r/R)^(3+δ) * ‖F‖ := by
  obtain ⟨δ,hδ,he⟩ := shell_remainder hcf h
  refine ⟨δ,hδ,fun r R hr hb F hf hξ => ?_⟩
  rw [predict_eq hμ hcf (hr.trans_le hb) (inside_mono hb hf),profile,← map_smul,
    ← map_sub,LinearIsometry.norm_map]
  exact he r R hr hb F hf hξ

end StressTensor.Shear
end
