module

public import UniqueCFT.Conformal.Radial.Cubic
public import UniqueCFT.Conformal.Radial.Level

/-! Magnetic-even sphere records with the symmetry of the off-diagonal
entry T₀₁. The swap parity removes the axial-vector channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {hs : IsScaleCovariant μ Δ} {x : Space μ}

/-- Double mirror character of a symmetric shear localized on the unit sphere. -/
structure Sector (x : Space μ) : Prop where
  even : Even hμ x
  first : reflect hμ (axis 0) x = -x
  second : reflect hμ (axis 1) x = -x
  third : reflect hμ (axis 2) x = x
  swap : reflect hμ (axis 1 - axis 0) x = x

variable {hμ}

theorem Sector.invert_fixed (h : Sector hμ x) : invert hμ x = x := by
  rw [← invert_axis,h.third,h.second,map_neg,h.first,neg_neg]

theorem Sector.primary (h : Sector hμ x) (hx : Mode hs d x) (hd : d ≤ 3) :
    Primary hμ hs d x :=
  hx.primary_of_parity hμ hd h.even h.invert_fixed

end StressTensor.Shear
end
