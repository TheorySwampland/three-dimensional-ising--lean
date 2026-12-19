module

public import StressTensor.IsingIII.EvenPair.Radial.Input
public import StressTensor.IsingIII.EvenPair.Exterior.Basic
import Mathlib.Tactic.Linarith

/-! Subtracting the marginal mean is an orthogonal projection. Passing
this centered input to any larger sphere keeps the same centering. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open MeasureTheory UniqueCFT.Radial UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Exterior (shellMap shellMap_apply)
open scoped RealInnerProductSpace

variable (μ : FieldLaw) (X : Plane.Place) (h u : ℝ)

def centerInput : Window μ X h →L[ℝ] Window μ X h :=
  ContinuousLinearMap.id ℝ _ - vacuumMap μ X h h

theorem centerInput_apply (f : Window μ X h) :
    (centerInput μ X h f).val = f.val - vacuumCoeff μ X h f • (vacuum μ).val := rfl

theorem centerInput_mean (f : Window μ X h) :
    (∫ ω, (centerInput μ X h f).val ω ∂μ.toMeasure) = 0 := by
  rw [← vacuumCoeff_apply]
  change ⟪(vacuum μ).val, (centerInput μ X h f).val⟫ = 0
  rw [centerInput_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    vacuum_norm, one_pow, mul_one]
  exact sub_self _

theorem centerInput_bound (f : Window μ X h) : ‖centerInput μ X h f‖ ≤ ‖f‖ := by
  change ‖(centerInput μ X h f).val‖ ≤ ‖f.val‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [centerInput_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    vacuum_norm, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm (vacuum μ).val]
  change ‖f.val‖ ^ 2 - 2 * (vacuumCoeff μ X h f * vacuumCoeff μ X h f) +
    vacuumCoeff μ X h f ^ 2 ≤ _
  linarith only [sq_nonneg (vacuumCoeff μ X h f)]

def centerMap : Window μ X h →L[ℝ] Window μ X u :=
  shellMap μ X h u - vacuumMap μ X h u

theorem centerMap_eq : centerMap μ X h u = shellMap μ X h u - vacuumMap μ X h u := rfl

theorem centerMap_apply (f : Window μ X h) :
    (centerMap μ X h u f).val =
      (sphereAt μ (Plane.join 0 X) u).starProjection (centerInput μ X h f).val := by
  have hv : (vacuum μ).val ∈ sphereAt μ (Plane.join 0 X) u :=
    ⟨vacuum_local μ _, vacuum_local μ _⟩
  rw [centerInput_apply, map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr hv]
  rfl

variable {μ X h u} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

theorem centerInput_even (f : Window μ X h) (he : spinLp hμ f.val = f.val) :
    spinLp hμ (centerInput μ X h f).val = (centerInput μ X h f).val := by
  rw [centerInput_apply, map_sub, map_smul, vacuum_spin, he]

theorem centerMap_pack (hu : 0 < u) (f : Window μ X h) :
    (centerMap μ X h u f).val = place hμ hs (Plane.join 0 X) u
      (pack hμ hs (Plane.join 0 X) u (centerInput μ X h f).val).val := by
  rw [centerMap_apply, place_pack hμ hs _ hu]

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (H : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "ν₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha

include H ha in
theorem centerMap_norm (X : Plane.Place) (hh : 0 < h) (hu : h ≤ u) :
    ‖centerMap (Probe.law η p) X h u‖ ≤ (h/u)^Δ := by
  have hu' := hh.trans_le hu
  have hq := (Real.rpow_pos_of_pos (div_pos hh hu') Δ).le
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro f
  change ‖(centerMap _ X h u f).val‖ ≤ _
  rw [centerMap_pack ν₀ (Probe.scale H p) hu', LinearIsometry.norm_map]
  exact (pack_centered H p ha hh hu (centerInput _ X h f).property
    (centerInput_mean _ X h f)).trans (mul_le_mul_of_nonneg_left (centerInput_bound _ X h f) hq)

end StressTensor.IsingIII.EvenPair.Radial
end
