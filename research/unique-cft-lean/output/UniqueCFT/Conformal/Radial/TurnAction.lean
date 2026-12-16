module

public import UniqueCFT.Conformal.Radial.TurnGeometry
public import UniqueCFT.Conformal.Radial.MirrorPrimary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! The one-parameter action of coordinate rotations, parametrized
by half the angle. Invariance under a quarter turn follows from just
one coordinate reflection and one transposition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    {hs : IsScaleCovariant μ Δ} {u : Space μ} {i j : Fin 3}

def turn (i j : Fin 3) (a : ℝ) : Space μ →ₗᵢ[ℝ] Space μ :=
  (reflect hμ (planeNormal i j a)).comp (reflect hμ (axis j))

theorem turn_apply (i j : Fin 3) (a : ℝ) (u : Space μ) :
    turn hμ i j a u = reflect hμ (planeNormal i j a) (reflect hμ (axis j) u) := rfl

@[simp] theorem turn_zero (i j : Fin 3) (u : Space μ) : turn hμ i j 0 u = u := by
  simp [turn_apply,planeNormal]

theorem turn_add (h : i ≠ j) (a b : ℝ) (u : Space μ) :
    turn hμ i j (a+b) u = turn hμ i j a (turn hμ i j b u) :=
  (reflect_triple hμ (mirror_normal_add h a b) (reflect hμ (axis j) u)).symm

theorem Primary.turn_primary (hu : Primary hμ hs d u) (i j : Fin 3) (a : ℝ) :
    Primary hμ hs d (turn hμ i j a u) :=
  (hu.reflect_primary hμ (axis j)).reflect_primary hμ (planeNormal i j a)

theorem turn_fixed_neg (h : i ≠ j) {a : ℝ} (hv : turn hμ i j a u = u) :
    turn hμ i j (-a) u = u := by
  have he := turn_add hμ h (-a) a u
  rw [neg_add_cancel,turn_zero,hv] at he
  exact he.symm

theorem turn_fixed_nat (h : i ≠ j) {a : ℝ} (hv : turn hμ i j a u = u) (n : ℕ) :
    turn hμ i j (n*a) u = u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,turn_add hμ h,hv,ih]

variable {hμ}

theorem CubicInvariant.quarter (hu : CubicInvariant hμ u) (h : i ≠ j) :
    turn hμ i j (π/4) u = u := by
  have he : planeNormal i j (π/4) = (√2/2) • (Radial.axis j - Radial.axis i) := by
    rw [planeNormal,Real.cos_pi_div_four,Real.sin_pi_div_four,smul_sub]
  rw [turn_apply,hu.axis,he,reflect_normal_smul hμ _ (by positivity),hu.swap i j h]

end UniqueCFT.Radial
end
