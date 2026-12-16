module

public import UniqueCFT.Conformal.FiniteChain.Derivative
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import Mathlib.Tactic.Linarith

/-! The three-vector entropy identity. A quadratic estimate on the
matrix coefficient defect replaces differentiation of the vectors
themselves and requires only first moments of the logarithms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open MeasureTheory Set UniqueCFT.Modular UniqueCFT.Modular.Logarithm
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_unit {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]
  simp

/-- The three matrix coefficients of a triangle of unit vectors. -/
theorem triangle_bound {u v z : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪z, v⟫_ℂ - ⟪u, v⟫_ℂ - ⟪z, u⟫_ℂ + 1‖ ≤
      2 - (⟪u, v⟫_ℂ).re - (⟪z, u⟫_ℂ).re := by
  have he : ⟪z, v⟫_ℂ - ⟪u, v⟫_ℂ - ⟪z, u⟫_ℂ + 1 = ⟪z - u, v - u⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_unit hu, sub_sub_eq_add_sub]
    abel
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  have hb := sq_nonneg (‖z - u‖ - ‖v - u‖)
  rw [sub_sq, norm_sub_rev v u, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    hz, hu, hv] at hb
  rw [norm_sub_rev v u]
  change ‖z - u‖ * ‖u - v‖ ≤ 2 - RCLike.re ⟪u, v⟫_ℂ - RCLike.re ⟪z, u⟫_ℂ
  linarith

variable [CompleteSpace E]

/-- A transport need only be isometric at the first vector in the
adjoint-product sense. The three diagonal matrix coefficients encode
the resulting entropy sum. -/
theorem entropy_add (S : StandardSubspace E) (x y z : E) (V : ℝ → E →L[ℂ] E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ∀ t, V t (motion S t x) = motion S t z)
    (hV : ∀ t, star (V t) (V t x) = x)
    (hI : ∀ t, ⟪z, V t x⟫_ℂ = ⟪y, motion S t y⟫_ℂ)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap S y) (Ioi 0))
    (hk : IntegrableOn (gap S z) (Ioi 0)) :
    entropy S z = entropy S x + entropy S y := by
  refine derivative_add (hasDerivAt_motion S x hi) (hasDerivAt_motion S y hj)
    (hasDerivAt_motion S z hk) ?_ ?_ ?_ ?_
  · rw [motion_zero, inner_unit hx]
  · rw [motion_zero, inner_unit hy]
  · rw [motion_zero, inner_unit hz]
  intro t
  have ht (w : E) : ⟪V t x, V t w⟫_ℂ = ⟪x, w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hV]
  have hu : ‖V t x‖ = 1 := by
    have he := congrArg Complex.re (ht x)
    rw [show (⟪V t x, V t x⟫_ℂ).re = ‖V t x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      inner_unit hx, Complex.one_re] at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  have he := triangle_bound hu ((motion S t).norm_map z |>.trans hz) hz
  have hf : ⟪V t x, motion S t z⟫_ℂ = ⟪x, motion S t x⟫_ℂ := by rw [← hxy, ht]
  rwa [hf, hI] at he

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
