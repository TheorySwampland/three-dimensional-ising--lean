module

public import StressTensor.Affine.Character
import Mathlib.Tactic.Linarith

/-! The two-scale affine family. Fix the physical cell width h before
sending the lattice mesh to zero. The auxiliary radius is h^(-ω) in
cell units and is independent of the mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Unit (Cell Channel)
open StressTensor.Affine (fixed fixed_local fixed_add fixed_smul rotate fixed_cube frame)
open StressTensor.Mirror (Character)

def coarseSide (h R : ℝ) : ℕ := Unit.oddWidth (h*R)

def coarseCutoff (ω h : ℝ) : ℝ := h^(-ω)

theorem coarseSide_odd (h R : ℝ) : Odd (coarseSide h R) := Unit.oddWidth_odd _

theorem coarseSide_pos (h R : ℝ) : 0 < coarseSide h R := (coarseSide_odd h R).pos

theorem coarseSide_bounds {h R : ℝ} (hR : 2 ≤ h*R) :
    h*R/2 ≤ (coarseSide h R:ℝ) ∧ (coarseSide h R:ℝ) ≤ 2*(h*R) := by
  have hb := abs_le.mp (Unit.oddWidth_distance (by linarith only [hR] : 0 ≤ h*R))
  unfold coarseSide
  constructor <;> linarith only [hR,hb.1,hb.2]

def coarse (ν : CriticalState) (ω h : ℝ) (A : Tensor) : Cell where
  radius R := (coarseSide h R:ℝ) * coarseCutoff ω h
  value R := fixed ν (coarseSide h R) (coarseCutoff ω h) A
  support R := fixed_local ν (coarseSide h R) (coarseCutoff ω h) A

theorem coarse_covariant (ν : CriticalState) (ω h : ℝ) : Cell.Covariant (coarse ν ω h) where
  add A B S := fixed_add _ _ _ _ _
  smul c A S := fixed_smul _ _ _ _ _
  perm a ha A S σ := by
    have he : rotate a A = Matrix.of (fun i j => A (a.axis i) (a.axis j)) := by
      ext i j
      simp [rotate,ha,Cube.sign]
    rw [← he]
    exact fixed_cube a A ν (coarseCutoff ω h) (coarseSide_odd h S) σ

theorem coarse_character (ν : CriticalState) (ω h : ℝ) (j : Channel) (R : ℝ) :
    Character (frame j) ((coarse ν ω h j.polarization).value R) :=
  Affine.fixed_character ν (coarseSide_odd h R) (coarseCutoff ω h) j

end StressTensor.Contact
end
