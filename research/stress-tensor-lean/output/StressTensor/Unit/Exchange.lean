module

public import StressTensor.Unit.Reconstruction
public import StressTensor.Unit.Trace
public import StressTensor.KernelScale.Cube
public import UniqueCFT.Model.Report.Spatial.Reflection

/-! Coordinate exchanges preserve the cube, unlike general orthogonal
motions. They transport the continuum stress representative at any moving
center. Two exchanges suffice to recover all five shear directions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Coupling (shiftLp pullback_local Rigid)
open StressTensor.KernelScale (space cubeMap)
open StressTensor.Shear (cube profile)
open Submodule

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}

theorem exchange_inverse (i j : Fin 3) : (Cube.exchange i j)⁻¹ = Cube.exchange i j := rfl

theorem exchange_motion (i j : Fin 3) (x : Point 2) :
    (Cube.exchange i j).act x = (mirror (axis j - axis i)).motion x :=
  funext fun k => (Cube.mirror_exchange i j x k).symm

theorem exchange_transform (i j : Fin 3) (A : Tensor) :
    permute (Cube.exchange i j) A = transform (householder (axis j - axis i)) A := by
  let Q := householder (axis j - axis i)
  have h (B : Tensor) (u v : Fin 3) : (Q * B) u v = B (Equiv.swap i j u) v := by
    have e := Cube.mirror_exchange i j (fun k => B k v) u
    rw [mirror_motion] at e
    exact e
  ext u v
  change A (Equiv.swap i j u) (Equiv.swap i j v) =
    (Q * A * Q.transpose).transpose v u
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.transpose_apply, h]

theorem exchange_pull (hμ : IsSubsequentialScalingLimit ν p a μ) (i j : Fin 3) :
    cubeMap hμ (Cube.exchange i j) = reflectLp hμ (axis j - axis i) := by
  have he : (Cube.exchange i j).rigid = mirror (axis j - axis i) :=
    Cube.exchange_rigid i j
  exact congrArg (fun g : Rigid => Lp.compMeasurePreservingₗᵢ
    (E := ℝ) (p := 2) ℝ g.sample (g.preserving hμ)) he

theorem exchange_cube (hμ : IsSubsequentialScalingLimit ν p a μ) (i j : Fin 3)
    (ρ : ℝ) (u : Ambient μ) :
    reflectLp hμ (axis j - axis i) (cube ρ u) =
      cube ρ (reflectLp hμ (axis j - axis i) u) := by
  let y := axis j - axis i
  let S := {x : Point 2 | ρ < ‖x‖}
  have hm : ∀ z ∈ space μ S, reflectLp hμ y z ∈ space μ S := by
    intro z hz
    have he : (mirror y).motion ⁻¹' S = S := by
      ext x
      change ρ < ‖(mirror (axis j - axis i)).motion x‖ ↔ ρ < ‖x‖
      rw [← exchange_motion, Cube.norm]
    have hp := (mirror y).sample_local S
    rw [he] at hp
    exact pullback_local ((mirror y).preserving hμ) hp hz
  refine (eq_starProjection_of_mem_of_inner_eq_zero
    (hm _ ((space μ S).starProjection_apply_mem u)) ?_).symm
  intro z hz
  rw [← (reflectLp hμ y).inner_map_map, map_sub, reflectLp_twice, reflectLp_twice]
  exact starProjection_inner_eq_zero _ _ (hm _ hz)

theorem exchange_stress (P : Native.Response hμ hs) (V : Point 2 → ℝ → Ambient μ)
    (i j : Fin 3) (x : Point 2) (ρ : ℝ) (A : Tensor) :
    cubeMap hμ (Cube.exchange i j)
      ((P.data V).stress (((Cube.exchange i j)⁻¹).act x) ρ A) =
      (P.data V).stress x ρ (permute (Cube.exchange i j) A) := by
  rw [exchange_pull, exchange_inverse, exchange_motion, P.stress_image, reflectLp_shift,
    mirror_twice, exchange_cube, P.stress_image, exchange_transform, P.W_mirror,
    profile, profile, map_smul, reflectLp_move, reflect_val]

end StressTensor.Unit
end
