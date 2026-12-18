module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common coefficient for a family of Hilbert-space outputs

Use the scalar projection at radius one as the single reference.
The error vanishes continuously even when the scalar changes sign.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter
open scoped RealInnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def factor (x u : E) : ℝ := ⟪u, x⟫ / ‖x‖ ^ 2

def defect (x y u v : E) : ℝ := ‖v - factor x u • y‖

theorem defect_nonneg (x y u v : E) : 0 ≤ defect x y u v := norm_nonneg _

theorem defect_continuous (x y : E) :
    Continuous (fun p : E × E => defect x y p.1 p.2) := by
  unfold defect factor
  fun_prop

theorem defect_tendsto {ι : Type*} {l : Filter ι} {u v : ι → E} {a b : E}
    (x y : E) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun j => defect x y (u j) (v j)) l (𝓝 (defect x y a b)) :=
  ((defect_continuous x y).tendsto (a,b)).comp (hu.prodMk_nhds hv)

theorem factor_map (J : E →ₗᵢ[ℝ] H) (x u : E) : factor (J x) (J u) = factor x u := by
  rw [factor, factor, LinearIsometry.norm_map, LinearIsometry.inner_map_map]

theorem defect_map (J : E →ₗᵢ[ℝ] H) (x y u v : E) :
    defect (J x) (J y) (J u) (J v) = defect x y u v := by
  rw [defect, factor_map, ← map_smul, ← map_sub, LinearIsometry.norm_map]
  rfl

theorem factor_scale (x u : E) (c : ℝ) : factor x (c • u) = c * factor x u := by
  rw [factor, factor, real_inner_smul_left, mul_div_assoc]

theorem defect_scale (x y u v : E) {c : ℝ} (hc : 0 ≤ c) :
    defect x y (c • u) (c • v) = c * defect x y u v := by
  rw [defect, factor_scale, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  rfl

theorem factor_error {x : E} (hx : 0 < ‖x‖) (u : E) (c : ℝ) :
    |factor x u - c| ≤ ‖u - c • x‖ / ‖x‖ := by
  have h₁ := abs_real_inner_le_norm (u - c • x) x
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h₁
  rw [factor, div_sub' (pow_pos hx 2).ne', mul_comm (‖x‖ ^ 2) c, abs_div, abs_of_pos (pow_pos hx 2),
    div_le_div_iff₀ (pow_pos hx 2) hx]
  exact (mul_le_mul_of_nonneg_right h₁ hx.le).trans_eq (by ring)

theorem defect_error {x : E} (hx : 0 < ‖x‖) (y u v : E) (c : ℝ) :
    defect x y u v ≤ ‖v - c • y‖ + (‖u - c • x‖ / ‖x‖) * ‖y‖ := by
  have he : v - factor x u • y = (v - c • y) - (factor x u - c) • y := by
    rw [sub_smul]
    abel
  rw [defect, he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (factor_error hx u c) (norm_nonneg _)

/-- The modulus of the fitted coefficient is fixed by the reference norm. -/
theorem factor_abs_limit {u : ℕ → E} {x : E} (hx : 0 < ‖x‖)
    (hu : Tendsto (fun j => ‖u j‖) atTop (𝓝 1))
    (he : Tendsto (fun j => defect x x (u j) (u j)) atTop (𝓝 0)) :
    Tendsto (fun j => |factor x (u j)|) atTop (𝓝 ‖x‖⁻¹) := by
  have h : Tendsto (fun j => ‖factor x (u j) • x‖) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_dist hu
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) he
    rw [Real.dist_eq]
    exact abs_norm_sub_norm_le (u j) (factor x (u j) • x)
  simpa only [norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hx.ne', one_div] using
    h.div_const ‖x‖

end StressTensor.Mirror
end
