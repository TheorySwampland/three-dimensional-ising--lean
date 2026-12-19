module

public import StressTensor.IsingIII.RealTime.Integral
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Actual
public import UniqueCFT.Conformal.Spectrum.Vacuum
public import StressTensor.IsingIII.RealTime.Transverse.Axis

/-! The unit-damped vacuum point in the original magnetic Hilbert
space. Its spatial translates are the same positive-gap vectors.
The right damping can be chosen freely on the invariant vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3)

/-- The physical tensor component includes its Wick phase. -/
def bT : GNS.space R := D.gap M 0 i j one_pos one_pos (GNS.vacuum R)

theorem bT_eq :
    bT D M i j = phase i j • D.bare M 0 (component i j) one_pos one_pos (GNS.vacuum R) := rfl

theorem bT_space (y : Place) :
    GNS.translation R (join 0 y) (bT D M i j) =
      D.gap M y i j one_pos one_pos (GNS.vacuum R) := by
  rw [bT, D.gap_space, zero_add, GNS.translation_vacuum]

theorem heat_fixes {s : ℝ} (hs : 0 ≤ s) :
    (timeHeat R).T s (GNS.vacuum R) = GNS.vacuum R :=
  heat_vacuum R Diamond.time time_future hs

theorem gap_vacuum (y : Place) {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    D.gap M y i j hs ht (GNS.vacuum R) = D.gap M y i j hs hu (GNS.vacuum R) := by
  apply ext_inner_left ℂ
  intro x
  exact D.gap_compatible M y i j hs ht hs hu rfl (by rw [heat_fixes ht.le, heat_fixes hu.le])

theorem bT_pair (ξ : GNS.space R) :
    ⟪ξ, bT D M i j⟫_ℂ = D.point M 0 i j ((timeHeat R).T 1 ξ) (GNS.vacuum R) := by
  have he := D.point_heat M 0 i j one_pos one_pos ξ (GNS.vacuum R)
  rw [heat_fixes zero_le_one] at he
  exact he.symm

theorem bT_heat {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    (timeHeat R).T (1-s) (D.gap M 0 i j hs one_pos (GNS.vacuum R)) = bT D M i j := by
  apply ext_inner_left ℂ
  intro x
  rw [bT, D.gap_shorten M _ _ _ one_pos one_pos hs one_pos hs₁ le_rfl,
    sub_self, (timeHeat R).zero]
  exact (heat_inner (spectrum R) (sub_nonneg.mpr hs₁) _ _).symm

theorem bT_smooth : Smooth R (bT D M i j) := by
  rw [← bT_heat D M i j (half_pos one_pos) (half_le_self zero_le_one)]
  exact smooth_heat (spectrum R) (by norm_num : 0 < (1 : ℝ)-1/2) _

/-- Scalar version of damping a smeared stress vacuum vector. -/
theorem bT_window (f : 𝓢(Point 2, ℂ)) (ξ : GNS.space R) :
    ⟪ξ, (timeHeat R).T 1 (D.stress M i j f (GNS.vacuum R))⟫_ℂ =
      ∫ y, ∫ t, f (join t y) *
        ⟪ξ, (evolution R).U t (GNS.translation R (join 0 y) (bT D M i j))⟫_ℂ := by
  have he := D.stress_heat M i j f one_pos one_pos ξ (GNS.vacuum R)
  have hu (t : ℝ) : (evolution R).U t (GNS.vacuum R) = GNS.vacuum R :=
    GNS.timeGroup_vacuum R Diamond.time t
  simp_rw [heat_fixes zero_le_one, hu] at he
  rw [← Transverse.E_real, Transverse.E_inner zero_le_one, he]
  simp_rw [bT_space, Band.time_inner]

end StressTensor.IsingIII.RealTime
end
