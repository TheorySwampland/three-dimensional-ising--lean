module

public import StressTensor.IsingIII.RealTime.Boundary.Regular
public import StressTensor.IsingIII.RealTime.Average.Basic
public import StressTensor.IsingIII.RealTime.Point
import Mathlib.Tactic.Ring

/-! Along the two slanted approaches to the common axis the residual
imaginary time factors give opposite orders of a single time average.
The same window occurs on both sides of the stress. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open Transverse
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H r d δ s t : ℝ} {w k : ℂ}
    {K : ℝ} {χ : ℝ → ℝ}

variable (hH : 0 < H) (hr : 0 < r) (hK : 0 < K+r)

include hK

theorem right_line (hs : 0 < s) (t : ℝ) :
    side D M y i j B ξ η hH hr ((s : ℂ) + t * Complex.I) ((K : ℂ) - t * Complex.I) =
      ⟪ξ, D.gap M y i j hH hs ((evolution R).U (-t)
        (B ((evolution R).U t ((timeHeat R).T (K+r) η))))⟫_ℂ := by
  have he : (K : ℂ) - t * Complex.I + r = ↑(K+r) + ↑(-t) * Complex.I := by
    simp only [Complex.ofReal_add,Complex.ofReal_neg]
    ring
  rw [side_right D M y i j B ξ η hH hr hs (by simp), right,
    add_sub_cancel_left, E_imag, he, E_line hK.le, neg_neg]

theorem left_line (hs : 0 < s) (hl : 0 < H-s) (hk : 0 ≤ K) (t : ℝ) :
    side D M y i j B ξ η hH hr (((-s : ℝ) : ℂ) + t * Complex.I)
      ((K : ℂ) - (((-s : ℝ) : ℂ) + t * Complex.I)) =
      ⟪(timeHeat R).T (H-s) ξ, (evolution R).U (-t)
        (B ((evolution R).U t (D.gap M y i j hs hK η)))⟫_ℂ := by
  let v := ((-s : ℝ) : ℂ) + t * Complex.I
  have hv : -v.re = s := by simp [v]
  have h₁ : (H : ℂ) + v = ((H-s : ℝ) : ℂ) + t * Complex.I := by
    simp only [v, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  have h₂ : -v - s = ((-t : ℝ) : ℂ) * Complex.I := by
    simp only [v, Complex.ofReal_neg]
    ring
  have he : D.gap M y i j hs hK η = D.gap M y i j hs hr ((timeHeat R).T K η) := by
    apply ext_inner_left ℂ
    intro x
    rw [D.gap_shorten M y i j hs hK hs hr le_rfl (le_add_of_nonneg_left hk),
      sub_self, (timeHeat R).zero, add_sub_cancel_right]
  change side D M y i j B ξ η hH hr v ((K : ℂ)-v) = _
  rw [side_left D M y i j B ξ η hH hr hs (by rw [hv]), left, h₁, h₂, sub_add_cancel,
    E_line' hl.le, E_imag, E_real, neg_neg, he]
  exact (heat_inner (spectrum R) hl.le ξ _).symm

theorem right_integral (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : 0 < s) :
    (∫ t : ℝ, χ t • side D M y i j B ξ η hH hr ((s : ℂ) + t * Complex.I)
        ((K : ℂ) - t * Complex.I)) =
      D.point M y i j ((timeHeat R).T H ξ)
        ((timeHeat R).T s (Average.op (evolution R) B hχ hc ((timeHeat R).T (K+r) η))) := by
  rw [D.point_heat M y i j hH hs, ← ContinuousLinearMap.adjoint_inner_left, Average.matrix]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [right_line D M y i j B ξ η hH hr hK hs, ← ContinuousLinearMap.adjoint_inner_left,
    Band.time_inner, neg_neg, Complex.real_smul]

theorem left_integral (hB : IsSelfAdjoint B) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : 0 < s) (hl : 0 < H-s) (hk : 0 ≤ K) :
    (∫ t : ℝ, χ t • side D M y i j B ξ η hH hr (((-s : ℝ) : ℂ) + t * Complex.I)
        ((K : ℂ) - (((-s : ℝ) : ℂ) + t * Complex.I))) =
      D.point M y i j ((timeHeat R).T s
        (Average.op (evolution R) B hχ hc ((timeHeat R).T (H-s) ξ))) ((timeHeat R).T (K+r) η) := by
  have had := (Average.selfAdjoint (evolution R) B hB hχ hc).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at had
  rw [D.point_heat M y i j hs hK, ← had, ContinuousLinearMap.adjoint_inner_left, Average.matrix]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [left_line D M y i j B ξ η hH hr hK hs hl hk, Band.time_inner, neg_neg, Complex.real_smul]

end StressTensor.IsingIII.RealTime.Boundary
end
