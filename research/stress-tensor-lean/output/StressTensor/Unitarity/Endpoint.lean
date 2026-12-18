module

public import StressTensor.Unitarity.Main
public import StressTensor.Unitarity.Half
import Mathlib.Tactic.Module

/-! At the threshold the shear is a highest-frequency vector in its
own plane. In the other two planes it has the least possible speed
of an antipodal orbit. The resulting quadratic relations determine the
spin-two multiplet and its vanishing first descendants. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The generator relations for the off-diagonal entry T₀₁. -/
structure ShearOrbit (A : Angular E) (u : E) : Prop where
  xx : A.X (A.X u) = -(4:ℝ) • u
  yy : A.Y (A.Y u) = -u
  zz : A.Z (A.Z u) = -u
  zx : A.Z (A.X u) = (2:ℝ) • A.Y u
  yx : A.Y (A.X u) = -(2:ℝ) • A.Z u

namespace ShearOrbit

variable {A : Angular E} {u : E}

theorem xz (h : ShearOrbit A u) : A.X (A.Z u) = A.Y u := by
  have he := A.ZX u
  rw [h.zx, two_smul] at he
  exact (add_left_cancel (sub_eq_iff_eq_add.mp he)).symm

theorem xy (h : ShearOrbit A u) : A.X (A.Y u) = -A.Z u := by
  rw [sub_eq_iff_eq_add.mp (A.XY u), h.yx]
  module

theorem yyz (h : ShearOrbit A u) : A.Y (A.Y (A.Z u)) = -(4:ℝ) • A.Z u := by
  rw [sub_eq_iff_eq_add.mp (A.YZ u), map_add, h.yx, sub_eq_iff_eq_add.mp (A.YZ (A.Y u)),
    h.xy, h.yy, map_neg]
  module

theorem zyz (h : ShearOrbit A u) : A.Z (A.Y (A.Z u)) = -(2:ℝ) • A.Y u := by
  have he := A.YZ (A.Z u)
  rw [h.zz, map_neg, h.xz] at he
  have he' : A.Z (A.Y (A.Z u)) + A.Y u = -A.Y u :=
    (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm
  rw [eq_sub_of_add_eq he']
  module

theorem casimir (h : ShearOrbit A u) : A.C u = (6:ℝ) • u := by
  rw [Angular.C, h.xx, h.yy, h.zz]
  module

theorem casimir_z (h : ShearOrbit A u) : A.C (A.Z u) = (6:ℝ) • A.Z u := by
  rw [Angular.C, h.xz, h.xy, h.yyz, h.zz, map_neg]
  module

end ShearOrbit

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ)

theorem sector_orbit (u : prim hμ hcf.1 d) (h : Shear.Sector hμ u.val) (hd : d ≤ 3) :
    ShearOrbit (rotations hμ hcf d) u := by
  let A := rotations hμ hcf d
  have hp : A.Positive d := rotations_positive hμ hcf d
  have hx : 2 * ‖u‖ ≤ ‖A.X u‖ := sector_speed hμ hcf u h
  have hy := half_turn hμ u.val h.first h.third
  have hz := half_turn hμ u.val h.second h.third
  have hy' : ‖u‖ ≤ ‖A.Y u‖ := half_lower hμ hcf (by decide) u hy
  have hz' : ‖u‖ ≤ ‖A.Z u‖ := half_lower hμ hcf (by decide) u hz
  have hs := A.casimir_le hp hd u
  rw [Angular.C_inner] at hs
  have h₁ := pow_le_pow_left₀ (by positivity) hx 2
  have h₂ := pow_le_pow_left₀ (by positivity) hy' 2
  have h₃ := pow_le_pow_left₀ (by positivity) hz' 2
  have hY : ‖A.Y u‖ = ‖u‖ := hy'.antisymm' (le_of_sq_le_sq
    (by linarith only [hs, h₁, h₃]) (norm_nonneg u))
  have hZ : ‖A.Z u‖ = ‖u‖ := hz'.antisymm' (le_of_sq_le_sq
    (by linarith only [hs, h₁, h₂]) (norm_nonneg u))
  obtain ⟨hxx, hzx, hyx⟩ := A.endpoint hp hd hx
  exact ⟨hxx, square_of_half hμ hcf (by decide) u hy hY,
    square_of_half hμ hcf (by decide) u hz hZ, hzx, hyx⟩

end StressTensor.Unitarity
end
