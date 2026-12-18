module

public import StressTensor.Native.Sphere
public import StressTensor.Shear.Cube
public import StressTensor.Joint.Data
public import StressTensor.KernelScale.Center

/-! The physical stress representative is the genuine projection on
the exterior of the cube, after moving the normalized spherical vector
to the specified center and radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Coupling (shiftLp)
open Shear KernelScale Submodule

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    (P : Response hμ hs) (V : Point 2 → ℝ → Ambient μ)

def data : Joint.ShellData μ where
  stress x ρ A := shiftLp hμ x (cube ρ (profile hs (P.W A) ρ))
  magnetic := V

theorem stress_image (x : Point 2) (ρ : ℝ) (A : Tensor) :
    (P.data V).stress x ρ A = shiftLp hμ x (cube ρ (profile hs (P.W A) ρ)) := rfl

theorem stress_zero (ρ : ℝ) (A : Tensor) :
    (P.data V).stress 0 ρ A = cube ρ (profile hs (P.W A) ρ) := by
  rw [stress_image, shiftLp_zero]

theorem stress_shift (x : Point 2) (ρ : ℝ) (A : Tensor) :
    (P.data V).stress x ρ A = shiftLp hμ x ((P.data V).stress 0 ρ A) := by
  rw [stress_zero, stress_image]

theorem stress_projection (x : Point 2) (ρ : ℝ) (A : Tensor) :
    (P.data V).stress x ρ A = (space μ {y | ρ < dist y x}).starProjection
      (shiftLp hμ x (profile hs (P.W A) ρ)) := by
  rw [projection_exterior hμ, shiftLp_add, neg_add_cancel, shiftLp_zero]
  rfl

theorem stress_mem (x : Point 2) (ρ : ℝ) (A : Tensor) :
    (P.data V).stress x ρ A ∈ space μ {y | ρ < dist y x} := by
  rw [stress_projection]
  exact starProjection_apply_mem _ _

theorem stress_inner (x : Point 2) (ρ : ℝ) (A : Tensor) {G : Ambient μ}
    (hG : G ∈ space μ {y | ρ < dist y x}) :
    ⟪(P.data V).stress x ρ A, G⟫ =
      ⟪shiftLp hμ x (profile hs (P.W A) ρ), G⟫ := by
  rw [stress_projection, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hG]

variable (hcf : IsConformalField μ Δ) (Q : Response hμ hcf.1) {r R : ℝ}

theorem stress_smaller (x : Point 2) (hr : 0 < r) (hb : r ≤ R) (A : Tensor) :
    (Q.data V).stress x R A = (space μ {y | R < dist y x}).starProjection
      (shiftLp hμ x (profile hcf.1 (Q.W A) r)) := by
  rw [projection_exterior hμ, shiftLp_add, neg_add_cancel, shiftLp_zero,
    stress_image, ← predict_profile hμ hcf (Q.W_mode hcf A) hr hb, cube_predict]
  rfl

theorem stress_tower (x : Point 2) (hr : 0 < r) (hb : r ≤ R) (A : Tensor) :
    (space μ {y | R < dist y x}).starProjection ((Q.data V).stress x r A) =
      (Q.data V).stress x R A := by
  rw [Q.stress_projection V x r, Q.stress_smaller V hcf x hr hb]
  have he : space μ {y | R < dist y x} ≤ space μ {y | r < dist y x} :=
    localSpace_mono μ (fun _ hy => lt_of_le_of_lt hb hy)
  exact DFunLike.congr_fun (starProjection_comp_starProjection_of_le he) _

end Response
end StressTensor.Native
end
