module

public import StressTensor.Unitarity.Realization
import Mathlib.Tactic.Linarith

/-! A primary vector odd under a half turn has speed at least one in
physical units. Equality implies the generator squares to minus the
identity on this vector, without assuming a spin decomposition. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

theorem half_turn (u : Space μ) (hi : reflect hμ (axis i) u = -u)
    (hj : reflect hμ (axis j) u = u) :
    turn hμ i j (π / 2) u = -u := by
  have he : planeNormal i j (π/2) = (-1:ℝ) • axis i := by
    simp [planeNormal]
  rw [turn_apply, hj, he, reflect_normal_smul hμ _ (by norm_num), hi]

theorem half_lower (hij : i ≠ j) (u : prim hμ hcf.1 d)
    (h : turn hμ i j (π / 2) u.val = -u.val) :
    ‖u‖ ≤ ‖J hμ hcf d i j u‖ := by
  have ht := antipodal_speed hμ hij (by positivity) h (J_deriv hμ hcf hij u)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
  change ‖u.val‖ ≤ ‖(J hμ hcf d i j u).val‖
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [ht]

theorem J_anti (hij : i ≠ j) (u : prim hμ hcf.1 d) {a : ℝ}
    (h : turn hμ i j a u.val = -u.val) :
    turn hμ i j a (J hμ hcf d i j u).val = -(J hμ hcf d i j u).val := by
  let L := (turn hμ i j a).toContinuousLinearMap
  have hd := J_deriv hμ hcf hij u
  have h₁ := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have he : (fun t => L (turn hμ i j t u.val)) =
      (fun t => -(turn hμ i j t u.val)) := by
    funext t
    change turn hμ i j a (turn hμ i j t u.val) = _
    rw [← turn_add hμ hij, add_comm, turn_add hμ hij, h, map_neg]
  have he' := h₁.unique (hd.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t => congrFun he t)))
  rw [map_smul] at he'
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  simp only [smul_neg]
  exact he'

private theorem sharp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E →ₗ[ℝ] E) (hX : ∀ u v, ⟪X u,v⟫ = -⟪u,X v⟫) (u : E)
    (he : ‖X u‖ = ‖u‖)
    (h : ∀ b : ℝ, ‖u + b • (X (X u) + u)‖ ≤ ‖X (u + b • (X (X u) + u))‖) :
    X (X u) = -u := by
  let w := X (X u) + u
  suffices hw : w = 0 from eq_neg_of_add_eq_zero_left hw
  by_contra hw
  have hw' := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hp : 0 < 1 + ‖X w‖ ^ 2 := by positivity
  let b : ℝ := ‖w‖ ^ 2 / (1 + ‖X w‖ ^ 2)
  have hb : 0 < b := div_pos hw' hp
  have hc : b * (1 + ‖X w‖ ^ 2) = ‖w‖ ^ 2 := div_mul_cancel₀ _ hp.ne'
  have hsq : ‖u + b • w‖ ^ 2 ≤ ‖X (u + b • w)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h b) 2
  rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg hb.le, he] at hsq
  have hinner : ⟪u,w⟫ - ⟪X u,X w⟫ = ‖w‖ ^ 2 := by
    have h₀ : ⟪X (X u) + u,w⟫ = ‖w‖^2 := real_inner_self_eq_norm_sq w
    rw [inner_add_left, hX (X u) w] at h₀
    linarith
  have hb' : 0 < b * ‖w‖^2 := mul_pos hb hw'
  linarith only [hsq, congrArg (fun s => b * s) hinner, congrArg (fun s => b * s) hc,
    hb', sq_nonneg b, sq_nonneg (b * ‖w‖)]

theorem square_of_half (hij : i ≠ j) (u : prim hμ hcf.1 d)
    (h : turn hμ i j (π / 2) u.val = -u.val) (he : ‖J hμ hcf d i j u‖ = ‖u‖) :
    J hμ hcf d i j (J hμ hcf d i j u) = -u := by
  apply sharp _ (J_skew hμ hcf i j) u he
  intro b
  refine half_lower hμ hcf hij _ ?_
  have h₂ := J_anti hμ hcf hij _ (J_anti hμ hcf hij u h)
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, h, h₂,
    neg_add, smul_add, smul_neg]

end StressTensor.Unitarity
end
