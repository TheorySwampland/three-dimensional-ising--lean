module

public import UniqueCFT.Conformal.Radial.TurnEstimate
public import UniqueCFT.Conformal.Radial.TurnSubdivision

/-! A cubic-invariant primary of radial energy at most three is
invariant under all spatial reflections. For spin-even modes in this
range the primary condition follows from the actual even mirror gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {u v : Space μ} {i j : Fin 3} {x y : Point 2}

theorem primary_turn_bound (hij : i ≠ j) (hd : d ≤ 3) : TurnBound hμ hcf.1 d i j :=
  TurnBound.of_tangent hij fun _ hu _ ht hs => turn_cost hμ hcf hu hij hd ht hs

theorem CubicInvariant.scalar (h : CubicInvariant hμ u) (hu : Primary hμ hcf.1 d u)
    (hd : d ≤ 3) : Scalar hμ u :=
  h.scalar_of_turn hu (primary_turn_bound hμ hcf (by decide) hd)
    (primary_turn_bound hμ hcf (by decide) hd)

theorem Mode.scalar_of_cubic (hw : Mode hcf.1 d u) (hd : d ≤ 3) (he : Even hμ u)
    (hc : CubicInvariant hμ u) : Scalar hμ u :=
  hc.scalar hμ hcf (hc.primary hw hd he) hd

theorem Mode.scalar_three (hw : Mode hcf.1 3 u) (he : Even hμ u)
    (hc : CubicInvariant hμ u) : Scalar hμ u :=
  hw.scalar_of_cubic hμ hcf le_rfl he hc

theorem cubic_two (hu : Primary hμ hcf.1 d u) (hv : Mode hcf.1 d v) (hd : d ≤ 3)
    (he : Even hμ v) (hc : CubicInvariant hμ v) (hr : 0 < r) (hs : 0 < s)
    (h₁ : r ≤ radius (y-x) / 2) (h₂ : s ≤ radius (y-x) / 2) :
    ⟪place hμ hcf.1 x r u.val,place hμ hcf.1 y s v.val⟫ =
      (r*s)^d * (radius (y-x))^(-2*d) * ⟪u,v⟫ :=
  scalar_two hμ hcf hu (hc.primary hv hd he) (hv.scalar_of_cubic hμ hcf hd he hc) hr hs h₁ h₂

end UniqueCFT.Radial
end
