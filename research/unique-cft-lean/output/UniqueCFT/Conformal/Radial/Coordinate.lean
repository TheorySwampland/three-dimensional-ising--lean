module

public import UniqueCFT.Conformal.Radial.Level
import Mathlib.Tactic.Ring

/-! The radial coordinate of a local square-integrable observable is
computed at any enclosing radius. It is independent of that radius and
transforms under a change of length by a pure power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp log exp_pos)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ e t r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ) {x : Ambient μ}

def shell (r : ℝ) : Ambient μ →L[ℝ] Space μ :=
  (sphere μ).orthogonalProjectionOnto.comp (move hs (log r)).toContinuousLinearMap

theorem shell_apply (r : ℝ) (x : Ambient μ) :
    shell hs r x = (sphere μ).orthogonalProjectionOnto (move hs (log r) x) := rfl

theorem shell_le (r : ℝ) (x : Ambient μ) : ‖shell hs r x‖ ≤ ‖x‖ :=
  ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq ((move hs (log r)).norm_map x)

theorem shell_at (r : ℝ) (w : Space μ) :
    shell hs r (move hs (-log r) w.val) = w := by
  rw [shell_apply,← move_add,add_neg_cancel,move_zero]
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr w.property)

include hμ in
theorem shell_grow (hr : 0 < r) (hb : r ≤ R) (hx : x ∈ localSpace μ (inside r)) :
    shell hcf.1 R x = S hcf.1 (log R - log r) (shell hcf.1 r x) := by
  have hi := move_inside hcf.1 hx (log r)
  rw [Real.exp_neg,Real.exp_log hr,inv_mul_cancel₀ hr.ne'] at hi
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  rw [shell_apply,shell_apply,S_project hμ hcf ht hi,← move_add,sub_add_cancel]

def coordinate (d r : ℝ) : Ambient μ →L[ℝ] Space μ :=
  r^d • (component hs d).comp (shell hs r)

theorem coordinate_apply (d r : ℝ) (x : Ambient μ) :
    coordinate hs d r x = r^d • component hs d (shell hs r x) := rfl

theorem coordinate_le (d : ℝ) (hr : 0 < r) (x : Ambient μ) :
    ‖coordinate hs d r x‖ ≤ r^d * ‖x‖ := by
  have h := (component hs d).le_of_opNorm_le (component_bound hs d) (shell hs r x)
  rw [one_mul] at h
  rw [coordinate_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hr d)]
  exact mul_le_mul_of_nonneg_left (h.trans (shell_le hs r x)) (Real.rpow_pos_of_pos hr d).le

include hμ in
theorem coordinate_grow (d : ℝ) (hr : 0 < r) (hb : r ≤ R)
    (hx : x ∈ localSpace μ (inside r)) :
    coordinate hcf.1 d R x = coordinate hcf.1 d r x := by
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  rw [coordinate_apply,coordinate_apply,shell_grow hμ hcf hr hb hx,component_scale hμ hcf d ht,
    smul_smul,Real.rpow_def_of_pos (hr.trans_le hb),Real.rpow_def_of_pos hr,← Real.exp_add,
    show log R*d + -(log R-log r)*d = log r*d by ring]

theorem coordinate_scale (d t : ℝ) (hr : 0 < r) (x : Ambient μ) :
    coordinate hs d (exp (-t)*r) (move hs t x) = exp (-t*d) • coordinate hs d r x := by
  rw [coordinate_apply,coordinate_apply,shell_apply,shell_apply,← move_add,
    Real.log_mul (exp_pos _).ne' hr.ne',Real.log_exp,
    show -t + log r + t = log r by ring,Real.mul_rpow (exp_pos _).le hr.le,
    Real.rpow_def_of_pos (exp_pos _),Real.log_exp,mul_smul]

theorem coordinate_at (d r : ℝ) (w : Space μ) :
    coordinate hs d r (move hs (-log r) w.val) = r^d • component hs d w := by
  rw [coordinate_apply,shell_at]

theorem coordinate_inner (d r : ℝ) (x : Ambient μ) {v : Space μ}
    (hv : Mode hs d v) :
    ⟪coordinate hs d r x,v⟫ = r^d * ⟪x,move hs (-log r) v.val⟫ := by
  rw [coordinate_apply]
  refine (real_inner_smul_left (component hs d (shell hs r x)) v (r^d)).trans ?_
  rw [component_inner,component_self hs hv,shell_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,move_inner]

end UniqueCFT.Radial
end
