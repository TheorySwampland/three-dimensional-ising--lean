module

public import StressTensor.IsingIII.Collision.Mirror
public import StressTensor.Primary.Basic
import StressTensor.ThreePoint.Weight
import StressTensor.Template
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize a reflected displacement using the same positive radius
on both sides of the magnetic pair difference. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Fusion

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def direction (u : Point 2) : Point 2 := (radius u)⁻¹ • u

theorem radius_reflect (u : Point 2) : radius (reflect u) = radius u := by
  simp [reflect, radius, Fin.sum_univ_three]

theorem radius_direction {u : Point 2} (hu : 0 < radius u) :
    radius (direction u) = 1 := by
  rw [direction, ThreePoint.scaled_radius (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']

theorem offset {u : Point 2} (hu : 0 < radius u) (t : ℝ) :
    (2 * t * radius u / 2) • direction u = t • u := by
  rw [direction, smul_smul, show 2 * t * radius u / 2 = t * radius u by ring,
    mul_inv_cancel_right₀ hu.ne']

/-- Two inverse radii arise from the shear polarization. -/
theorem normalized_angular (p u y w : Point 2) :
    contract (Primary.shear (direction u) (direction (reflect u))) (threePointTensor p y w) =
      (radius u)⁻¹ * (radius u)⁻¹ * angular p u y w := by
  simp only [Primary.shear, direction, radius_reflect, Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec, smul_smul, ← smul_sub, angular]
  exact contract_smul_left ..

theorem head_eq (L : MixedKernel) (p y w : Point 2) (A : Tensor) :
    Primary.head L (k := 0) Fin.elim0 ![y, w] Fin.elim0 p A =
      L 1 2 ![p] ![y, w] ![A] := by
  have h₁ : (Fin.cons p Fin.elim0 : Config 2 1) = ![p] := by
    funext i
    fin_cases i
    rfl
  have h₂ : (Fin.cons A Fin.elim0 : Fin 1 → Tensor) = ![A] := by
    funext i
    fin_cases i
    rfl
  rw [Primary.head, h₁, h₂]

/-- Account for the full separation and both factors of the unit direction. -/
theorem profile_eq {Δ : ℝ} {L : MixedKernel} (hL : HasMagneticThreePoint Δ L)
    (C : ℝ) {x : Space} (hx : x ∈ region) :
    profile Δ C x =
      radius (x 1) ^ (3 - 2 * Δ) *
        (-(3 * Δ) / (8 * Real.pi * C) *
          Primary.head L (k := 0) Fin.elim0 ![x 2, x 3] Fin.elim0 (x 0)
            (Primary.shear (direction (x 1)) (direction (reflect (x 1))))) := by
  obtain ⟨hu, hpy, hpw, hyw⟩ := hx
  have hr := UniqueCFT.radius_pos_of_ne _ hu
  have he : radius (x 1) ^ (3 - 2 * Δ) * ((radius (x 1))⁻¹ * (radius (x 1))⁻¹) =
      radius (x 1) ^ (1 - 2 * Δ) := by
    rw [Real.rpow_sub hr, Real.rpow_sub hr]
    norm_num
    field_simp
  rw [head_eq, hL _ _ _ hpy hpw hyw, normalized_angular, profile, ← he]
  ring

end StressTensor.IsingIII.Collision.Fusion
end
