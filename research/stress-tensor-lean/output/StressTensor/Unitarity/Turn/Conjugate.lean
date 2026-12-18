module

public import StressTensor.Unitarity.Turn.Derivative
public import StressTensor.Unitarity.Finite.Direction
public import StressTensor.Unitarity.Gram.Pair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! The transverse Gram form reads the rotation generator. Acting on
both primary arguments of this form rotates the differentiated directions
by the inverse angle. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {i j k : Fin 3}

theorem J_pair (hij : i ≠ j) (x y : prim hμ hcf.1 d) :
    ⟪descendant hμ hcf.1 d (axis i) x.val, descendant hμ hcf.1 d (axis j) y.val⟫ =
      2 * ⟪x, J hμ hcf d i j y⟫ :=
  transverse hμ hcf (prim_primary hμ hcf.1 d x) (prim_primary hμ hcf.1 d y)
    hij (X := (J hμ hcf d i j y).val) (J_deriv hμ hcf hij y)

private theorem skew_flip {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E →ₗ[ℝ] E) (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫)
    (h : ∀ x y, 2 * ⟪x, X y⟫ = 2 * ⟪y, Y x⟫) (y : E) : X y = -Y y := by
  refine ext_inner_left ℝ fun x => ?_
  rw [inner_neg_right, ← hY, real_inner_comm y (Y x)]
  exact mul_left_cancel₀ two_ne_zero (h x y)

theorem J_swap (i j : Fin 3) (y : prim hμ hcf.1 d) :
    J hμ hcf d i j y = -J hμ hcf d j i y := by
  refine skew_flip (E := ↥(prim hμ hcf.1 d)) (J hμ hcf d i j) (J hμ hcf d j i)
    (J_skew hμ hcf j i) ?_ y
  intro x v
  by_cases hij : i = j
  · subst j
    simp
  rw [← J_pair hμ hcf hij, ← J_pair hμ hcf (Ne.symm hij), real_inner_comm]

theorem turn_descendant (i j : Fin 3) (t d : ℝ) (w : Point 2) (x : Space μ) :
    turn hμ i j t (descendant hμ hcf.1 d w x) =
      descendant hμ hcf.1 d (planeTurn i j t w) (turn hμ i j t x) := by
  rw [turn_apply, reflect_descendant, reflect_descendant]
  rfl

theorem turn_axis_inverse (hij : i ≠ j) (t : ℝ) :
    planeTurn i j (-t) (axis i) =
      cos (2*t) • axis i + (-sin (2*t)) • axis j := by
  funext l
  by_cases hi : l = i
  · subst l
    rw [planeTurn_i hij]
    simp [axis_other hij, axis_other hij.symm]
  by_cases hj : l = j
  · subst l
    rw [planeTurn_j hij]
    simp [axis_other hij]
  rw [planeTurn_other hi hj]
  simp [axis_other (Ne.symm hi), axis_other (Ne.symm hj)]

theorem turn_axis_fixed (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) :
    planeTurn i j t (axis k) = axis k := by
  funext l
  by_cases hi : l = i
  · subst l
    rw [planeTurn_i hij]
    simp [axis_other hik.symm, axis_other hjk.symm]
  by_cases hj : l = j
  · subst l
    rw [planeTurn_j hij]
    simp [axis_other hik.symm, axis_other hjk.symm]
  exact planeTurn_other hi hj _ _

private theorem scaled_left (s : ℝ) (x y : Space μ) :
    ⟪s • x, y⟫ = s * ⟪x, y⟫ := real_inner_smul_left x y s

theorem J_conjugate (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y : prim hμ hcf.1 d) (t : ℝ) :
    ⟪primTurn hμ hcf d i j t x, J hμ hcf d i k (primTurn hμ hcf d i j t y)⟫ =
      cos (2*t) * ⟪x, J hμ hcf d i k y⟫ - sin (2*t) * ⟪x, J hμ hcf d j k y⟫ := by
  have hv := (prim_primary hμ hcf.1 d x).mode
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← J_pair hμ hcf hik, primTurn_val, primTurn_val,
    ← (turn hμ i j (-t)).inner_map_map, turn_descendant hμ hcf, turn_descendant hμ hcf,
    ← turn_add hμ hij, ← turn_add hμ hij, neg_add_cancel, turn_zero, turn_zero,
    turn_axis_inverse hij, turn_axis_fixed hij hik hjk,
    descendant_direction hμ hcf hv, inner_add_left]
  rw [scaled_left, scaled_left, J_pair hμ hcf hik, J_pair hμ hcf hjk]
  ring

end StressTensor.Unitarity
end
