module

public import StressTensor.IsingIII.RealTime.Form
public import UniqueCFT.Conformal.Magnetic.HeatAction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The two derivatives of a matrix element on opposite sides of a
positive heat buffer. The first slot is conjugate linear, so the common
backward real-time motion gives minus i times the opposite heat motion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (energy hasDerivAt_energy)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2}

/-- The Euclidean time derivative with fixed outer planes. -/
def slope (A : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R) : ℂ :=
  ⟪(timeHeat R).T 1 ξ, A (energy (evolution R) ((timeHeat R).T 1 η))⟫_ℂ -
    ⟪energy (evolution R) ((timeHeat R).T 1 ξ), A ((timeHeat R).T 1 η)⟫_ℂ

theorem heat_plus (ξ : GNS.space R) :
    HasDerivAt (fun s : ℝ => (timeHeat R).T (1 + s) ξ)
      (-energy (evolution R) ((timeHeat R).T 1 ξ)) 0 := by
  have ht := (UniqueCFT.Magnetic.heat_derivative (spectrum R) one_pos ξ).scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_add 1) (add_zero _).symm
  rw [one_smul] at ht
  exact ht

theorem heat_minus (η : GNS.space R) :
    HasDerivAt (fun s : ℝ => (timeHeat R).T (1 - s) η)
      (energy (evolution R) ((timeHeat R).T 1 η)) 0 := by
  have ht := (UniqueCFT.Magnetic.heat_derivative (spectrum R) one_pos η).scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (sub_zero _).symm
  rw [neg_smul, one_smul, neg_neg] at ht
  exact ht

theorem orbit_back (ξ : GNS.space R) :
    HasDerivAt (fun s : ℝ => (timeHeat R).T 1 ((evolution R).U (-s) ξ))
      (-Complex.I • energy (evolution R) ((timeHeat R).T 1 ξ)) 0 := by
  have hh := hasDerivAt_energy (evolution R) (smooth_heat (spectrum R) one_pos ξ).mem
  have ht := hh.scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (show (0 : ℝ) = -0 by simp)
  rw [neg_smul, one_smul] at ht
  rw [neg_smul]
  exact ht.congr_of_eventuallyEq (Eventually.of_forall fun s => (timeHeat R).commute 1 zero_le_one
    (-s) ξ)

variable (A : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)

theorem heat_slope :
    HasDerivAt (fun s : ℝ => ⟪(timeHeat R).T (1+s) ξ, A ((timeHeat R).T (1-s) η)⟫_ℂ)
      (slope A ξ η) 0 := by
  have hh := (heat_plus ξ).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (heat_minus η))
  simp only [Function.comp_apply, add_zero, sub_zero, inner_neg_left] at hh
  rw [slope, sub_eq_add_neg]
  exact hh

theorem orbit_slope :
    HasDerivAt (fun s : ℝ => ⟪(timeHeat R).T 1 ((evolution R).U (-s) ξ),
      A ((timeHeat R).T 1 ((evolution R).U (-s) η))⟫_ℂ)
      (-Complex.I * slope A ξ η) 0 := by
  have hh := (orbit_back ξ).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (orbit_back η))
  change HasDerivAt _ (⟪(timeHeat R).T 1 ((evolution R).U (-0) ξ),
    A (-Complex.I • energy (evolution R) ((timeHeat R).T 1 η))⟫_ℂ +
    ⟪-Complex.I • energy (evolution R) ((timeHeat R).T 1 ξ),
      A ((timeHeat R).T 1 ((evolution R).U (-0) η))⟫_ℂ) 0 at hh
  rw [neg_zero, (evolution R).zero, one_apply_eq_self, one_apply_eq_self, map_smul,
    inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg, neg_mul] at hh
  simp only [slope, mul_sub, neg_mul, sub_neg_eq_add]
  exact hh

end StressTensor.IsingIII.RealTime.Conservation
end
