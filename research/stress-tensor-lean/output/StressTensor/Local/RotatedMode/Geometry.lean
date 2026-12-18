module

public import StressTensor.Local.Grid.Rigid.Pair
public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.Radial.Mirror
import StressTensor.Shear.Cube
import UniqueCFT.Analysis.HarmonicProfile

/-! A pulled smooth Fourier test fits the doubled observation cube.
The induced transformation of its L² representative is exact. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedMode

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Coupling UniqueCFT.Radial
open StressTensor.Affine.Rotated (coord coord_preserving)

theorem pull_support (g : Rigid) (hg : g.shift = 0) {M : ℕ} {φ : RealTest}
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    tsupport (g.pull φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < ((2 * M : ℕ) : ℝ)} := by
  rw [show ⇑(g.pull φ) = ⇑φ ∘ ⇑g.motion from funext (g.pull_apply φ), tsupport_comp_eq_preimage]
  intro x hx
  have h : ‖g.motion x‖ < (M : ℝ) := hφ hx
  have he : QFTModel.Ising3D.QuantumFieldTheory.radius (g.motion x) =
      QFTModel.Ising3D.QuantumFieldTheory.radius x := by
    rw [g.motion_apply, hg, add_zero]
    exact TwoPoint.radius_mulVec g.orthogonal x
  change ‖x‖ < ((2 * M : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ((UniqueCFT.norm_le_euclidean_radius x).trans_eq he.symm).trans_lt
    ((Shear.radius_bound _).trans_lt (mul_lt_mul_of_pos_left h zero_lt_two))

theorem pulled_support (u : Point 2) {M : ℕ} {φ : RealTest}
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M : ℝ)}) :
    tsupport ((mirror u).pull φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < ((2 * M : ℕ) : ℝ)} :=
  pull_support (mirror u) rfl hφ

theorem coord_motion (g : Rigid) (x : Point 2) : g.motion (coord g.Q g.shift x) = x := by
  rw [g.motion_apply, coord, Matrix.mulVec_mulVec, mul_eq_one_comm.mp g.orthogonal,
    Matrix.one_mulVec, sub_add_cancel]

theorem turned (g : Rigid) (φ : RealTest) :
    Grid.Rigid.turn g.orthogonal g.shift ((g.pull φ).toLp 2 volume) = φ.toLp 2 volume := by
  apply Lp.ext
  refine ((Grid.Rigid.turn_ae g.orthogonal g.shift _).trans
    ((coord_preserving g.orthogonal g.shift).quasiMeasurePreserving.ae_eq_comp
      ((g.pull φ).coeFn_toLp 2 volume))).trans ?_
  refine EventuallyEq.trans ?_ (φ.coeFn_toLp 2 volume).symm
  exact Filter.Eventually.of_forall fun x => by
    rw [Function.comp_apply, Rigid.pull_apply, coord_motion]

theorem turn_pull (u : Point 2) (φ : RealTest) :
    Grid.Rigid.turn (householder_orthogonal u) 0 (((mirror u).pull φ).toLp 2 volume) =
      φ.toLp 2 volume :=
  turned (mirror u) φ

theorem pulled_norm (u : Point 2) (φ : RealTest) :
    ‖((mirror u).pull φ).toLp 2 volume‖ = ‖φ.toLp 2 volume‖ := by
  rw [← turn_pull u φ, LinearIsometry.norm_map]

end StressTensor.Local.RotatedMode
end
