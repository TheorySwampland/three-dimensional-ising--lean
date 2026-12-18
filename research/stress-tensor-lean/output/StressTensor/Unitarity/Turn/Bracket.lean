module

public import StressTensor.Unitarity.Turn.Velocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Differentiate the rotation of the transverse Gram form on both
arguments. The two factors of two arise from the same angular convention. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real
open scoped RealInnerProductSpace

theorem bracket_of_conjugate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : ℝ → E →ₗᵢ[ℝ] E) (X Y Z : E →ₗ[ℝ] E)
    (h0 : ∀ x, U 0 x = x)
    (hd : ∀ x, HasDerivAt (fun t => U t x) ((2:ℝ) • X x) 0)
    (hs : ∀ x y, ⟪X x, y⟫ = -⟪x, X y⟫)
    (hc : ∀ (u v : E) (t : ℝ), ⟪U t u, Y (U t v)⟫ =
      cos (2*t) * ⟪u, Y v⟫ - sin (2*t) * ⟪u, Z v⟫)
    (v : E) : X (Y v) - Y (X v) = Z v := by
  refine ext_inner_left ℝ fun u => ?_
  have hY : HasDerivAt (fun t => Y (U t v)) ((2:ℝ) • Y (X v)) 0 := by
    rw [← map_smul]
    exact (LinearMap.toContinuousLinearMap Y).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hd v)
  have hL := (hd u).inner ℝ hY
  have ht : HasDerivAt (fun t : ℝ => 2*t) 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul 2
  have hR := (ht.cos.mul_const ⟪u, Y v⟫).sub (ht.sin.mul_const ⟪u, Z v⟫)
  simp only [hc, h0, real_inner_smul_left, real_inner_smul_right, hs] at hL
  have he := hL.unique hR
  simp only [mul_zero, sin_zero, cos_zero, neg_zero, zero_mul, one_mul, zero_sub] at he
  rw [inner_sub_right]
  linarith only [he]

end StressTensor.Unitarity
end
