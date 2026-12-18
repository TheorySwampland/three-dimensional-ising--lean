module

public import StressTensor.Unitarity.Turn
public import StressTensor.Unitarity.Realization

/-! Unitarity bound for the actual radial isometric action. The finite
primary space, rotation derivatives, commutators and Gram inequality
all come from the given critical Ising tangent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

def rotations (d : ℝ) : Angular (prim hμ hcf.1 d) where
  X := J hμ hcf d 0 1
  Y := J hμ hcf d 0 2
  Z := J hμ hcf d 1 2
  XY := J_XY hμ hcf
  YZ := J_YZ hμ hcf
  ZX := J_ZX hμ hcf
  skewX := J_skew hμ hcf 0 1
  skewY := J_skew hμ hcf 0 2
  skewZ := J_skew hμ hcf 1 2

theorem rotations_positive (d : ℝ) : (rotations hμ hcf d).Positive d :=
  angular_positive hμ hcf _ rfl rfl rfl

/-- At every positive energy, angular speed is strictly below energy. -/
theorem strict_J (hd : 0 < d) (u : prim hμ hcf.1 d) (hu : u ≠ 0) :
    ‖J hμ hcf d 0 1 u‖ < d * ‖u‖ :=
  (rotations hμ hcf d).strict (rotations_positive hμ hcf d) hd hu

/-- The sharper low-energy estimate has equality only at the endpoint. -/
theorem slow_J (hd : d < 3) (u : prim hμ hcf.1 d) (hu : u ≠ 0) :
    ‖J hμ hcf d 0 1 u‖ < 2 * ‖u‖ :=
  (rotations hμ hcf d).strict_speed (rotations_positive hμ hcf d) hd hu

theorem quarter_bound (hu : Primary hμ hcf.1 d x) (hx : x ≠ 0)
    (ht : turn hμ 0 1 (π/4) x = -x) : 3 ≤ d := by
  let u : prim hμ hcf.1 d := ⟨x,hu⟩
  have hn : u ≠ 0 := fun he => hx (congrArg Subtype.val he)
  by_contra! hd
  exact (slow_J hμ hcf hd u hn).not_ge
    (chord hμ ht (J_deriv hμ hcf (by decide) u))

/-- The double-mirror character of a symmetric shear cannot occur
at an energy below three. -/
theorem sector_bound (hu : Primary hμ hcf.1 d x) (hx : x ≠ 0)
    (h : Shear.Sector hμ x) (_hd : d ≤ 3) : 3 ≤ d :=
  quarter_bound hμ hcf hu hx (quarter hμ h)

theorem sector_mode_bound (hm : Mode hcf.1 d x) (hx : x ≠ 0) (h : Shear.Sector hμ x) :
    3 ≤ d := by
  rcases le_total 3 d with hd | hd
  · exact hd
  exact sector_bound hμ hcf (h.primary hm hd) hx h hd

end StressTensor.Unitarity
end
