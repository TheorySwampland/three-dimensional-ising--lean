module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A skew endomorphism attains its norm on a unit vector. The square
acts on that vector by minus the squared extremal norm. -/

@[expose] public section
namespace StressTensor.Unitarity

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem skew_square_at_max (X : E →ₗ[ℝ] E) (hX : ∀ u v : E, ⟪X u,v⟫ = -⟪u,X v⟫)
    {u : E} (hu : ‖u‖ = 1) (hmax : ∀ v, ‖X v‖ ≤ ‖X u‖ * ‖v‖) :
    X (X u) = -(‖X u‖ ^ 2) • u := by
  have hbound := pow_le_pow_left₀ (norm_nonneg _) (hmax (X u)) 2
  have hzero : ‖X (X u) + ‖X u‖ ^ 2 • u‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_add_sq_real, real_inner_smul_right, hX, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hu]
    linarith only [hbound]
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

theorem exists_skew_max [FiniteDimensional ℝ E] [Nontrivial E]
    (X : E →ₗ[ℝ] E) (hX : ∀ u v : E, ⟪X u,v⟫ = -⟪u,X v⟫) :
    ∃ u : E, ‖u‖ = 1 ∧ (∀ v, ‖X v‖ ≤ ‖X u‖ * ‖v‖) ∧ X (X u) = -(‖X u‖ ^ 2) • u := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    X.continuous_of_finiteDimensional.norm.continuousOn
  have hun : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hbound (v : E) : ‖X v‖ ≤ ‖X u‖ * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hv0 := norm_pos_iff.mpr hv
    have hvn : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
    have hv' : ‖X (‖v‖⁻¹ • v)‖ ≤ ‖X u‖ := hmax hvn
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0),
      inv_mul_eq_div, div_le_iff₀ hv0] at hv'
    exact hv'
  exact ⟨u, hun, hbound, skew_square_at_max X hX hun hbound⟩

end StressTensor.Unitarity
