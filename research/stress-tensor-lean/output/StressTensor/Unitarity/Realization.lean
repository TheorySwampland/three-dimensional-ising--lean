module

public import StressTensor.Unitarity.Strict
public import StressTensor.Unitarity.Turn.Derivative
public import StressTensor.Unitarity.Gram
public import StressTensor.Unitarity.Chord
public import StressTensor.Shear.Sector

/-! The infinitesimal and discrete rotation constraints on actual primary
vectors. Only the second mirror and the swap symmetry are needed for the
quarter turn. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

/-- The Gram estimate transfers to any presentation with the indicated
three coordinate generators. -/
theorem angular_positive (A : Angular (prim hμ hcf.1 d))
    (hX : A.X = J hμ hcf d 0 1) (hY : A.Y = J hμ hcf d 0 2) (hZ : A.Z = J hμ hcf d 1 2) :
    A.Positive d := by
  intro v
  rw [Angular.pair_self, Angular.pair_L, hX, hY, hZ]
  exact gram hμ hcf (prim_primary _ _ _ v.1) (prim_primary _ _ _ v.2.1)
    (prim_primary _ _ _ v.2.2) (J_deriv hμ hcf (by decide : (0:Fin 3) ≠ 1) v.2.1)
    (J_deriv hμ hcf (by decide : (0:Fin 3) ≠ 2) v.2.2)
    (J_deriv hμ hcf (by decide : (1:Fin 3) ≠ 2) v.2.2)

/-- The application of the Gram form to descendants is an identity of vectors. -/
theorem angular_null (A : Angular (prim hμ hcf.1 d))
    (hX : A.X = J hμ hcf d 0 1) (hY : A.Y = J hμ hcf d 0 2) (hZ : A.Z = J hμ hcf d 1 2)
    (v : Angular.Row (prim hμ hcf.1 d)) :
    d * Angular.pair v v + Angular.pair v (A.L v) = 0 ↔
      descendant hμ hcf.1 d (axis 0) v.1.val +
      descendant hμ hcf.1 d (axis 1) v.2.1.val +
      descendant hμ hcf.1 d (axis 2) v.2.2.val = 0 := by
  rw [Angular.pair_self, Angular.pair_L, hX, hY, hZ]
  exact gram_null_iff hμ hcf (prim_primary _ _ _ v.1) (prim_primary _ _ _ v.2.1)
    (prim_primary _ _ _ v.2.2) (J_deriv hμ hcf (by decide : (0:Fin 3) ≠ 1) v.2.1)
    (J_deriv hμ hcf (by decide : (0:Fin 3) ≠ 2) v.2.2)
    (J_deriv hμ hcf (by decide : (1:Fin 3) ≠ 2) v.2.2)

theorem quarter (h : Shear.Sector hμ x) : turn hμ 0 1 (π/4) x = -x := by
  have he : planeNormal 0 1 (π/4) = (√2/2) • (axis 1 - axis 0) := by
    rw [planeNormal, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_sub]
  rw [turn_apply, h.second, map_neg, he, reflect_normal_smul hμ _ (by positivity), h.swap]

theorem sector_speed (u : prim hμ hcf.1 d) (h : Shear.Sector hμ u.val) :
    2 * ‖u‖ ≤ ‖J hμ hcf d 0 1 u‖ :=
  chord hμ (quarter hμ h) (J_deriv hμ hcf (by decide) u)

end StressTensor.Unitarity
end
