module

public import StressTensor.Unitarity.Gram.Pair
import Mathlib.Tactic.Ring

/-! The level-one Gram form on three arbitrary primary vectors of a
common radial dimension. The normalization of each rotation generator
uses physical angle, twice the parameter of the radial turn. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v w : Space μ}
    (hu : Primary hμ hcf.1 d u) (hv : Primary hμ hcf.1 d v) (hw : Primary hμ hcf.1 d w)
    {X Y Z : Space μ}
    (hX : HasDerivAt (fun a => turn hμ 0 1 a v) ((2 : ℝ) • X) 0)
    (hY : HasDerivAt (fun a => turn hμ 0 2 a w) ((2 : ℝ) • Y) 0)
    (hZ : HasDerivAt (fun a => turn hμ 1 2 a w) ((2 : ℝ) • Z) 0)

include hu hv hw hX hY hZ

/-- Exact norm of the sum of the three descendants. Vanishing of the
Gram form therefore gives an equality of vectors at the next level. -/
theorem gram_norm :
    ‖descendant hμ hcf.1 d (axis 0) u + descendant hμ hcf.1 d (axis 1) v +
      descendant hμ hcf.1 d (axis 2) w‖ ^ 2 =
    2 * (d * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) +
      2 * (⟪u, X⟫ + ⟪u, Y⟫ + ⟪v, Z⟫)) := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, diagonal hμ hcf hu,
    diagonal hμ hcf hv, diagonal hμ hcf hw,
    transverse hμ hcf hu hv (by decide : (0 : Fin 3) ≠ 1) hX,
    transverse hμ hcf hu hw (by decide : (0 : Fin 3) ≠ 2) hY,
    transverse hμ hcf hv hw (by decide : (1 : Fin 3) ≠ 2) hZ]
  ring

theorem gram :
    0 ≤ d * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) + 2 * (⟪u, X⟫ + ⟪u, Y⟫ + ⟪v, Z⟫) := by
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans_eq (gram_norm hμ hcf hu hv hw hX hY hZ)) zero_lt_two

theorem gram_null_iff :
    d * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) + 2 * (⟪u, X⟫ + ⟪u, Y⟫ + ⟪v, Z⟫) = 0 ↔
    descendant hμ hcf.1 d (axis 0) u + descendant hμ hcf.1 d (axis 1) v +
      descendant hμ hcf.1 d (axis 2) w = 0 := by
  rw [iff_comm, ← norm_eq_zero, ← sq_eq_zero_iff, gram_norm hμ hcf hu hv hw hX hY hZ,
    mul_eq_zero, or_iff_right two_ne_zero]

end StressTensor.Unitarity
end
