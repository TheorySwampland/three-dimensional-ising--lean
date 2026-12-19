module

public import StressTensor.IsingIII.EvenPair.Radial.Coefficient
import Mathlib.Tactic.Ring

/-! Operator bounds on the actual spherical readings. The constants are
one and both error exponents are independent of the two radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open UniqueCFT.Radial UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Odd (magnet insertAt)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ h u : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

private theorem placed_bound {X : Plane.Place} (d : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (f : Window μ X h) (u : ℝ) :
    ‖place hμ hs (Plane.join 0 X) u
      (k • component hs d (pack hμ hs (Plane.join 0 X) h f.val)).val‖ ≤ k * ‖f‖ := by
  rw [LinearIsometry.norm_map]
  change ‖k • component hs d (pack hμ hs (Plane.join 0 X) h f.val)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hk]
  have hb := (component hs d).le_of_opNorm_le (component_bound hs d)
    (pack hμ hs (Plane.join 0 X) h f.val)
  rw [one_mul] at hb
  exact mul_le_mul_of_nonneg_left (hb.trans (pack_bound hμ hs _ _ _)) hk

private theorem placed_error {X : Plane.Place} {d : ℝ} (hd : 0 < d)
    (hu : 0 < u) (f : Window μ X h) (g : Window μ X u)
    (hg : g.val = place hμ hcf.1 (Plane.join 0 X) u
      ((h/u)^d • component hcf.1 d (pack hμ hcf.1 (Plane.join 0 X) h f.val)).val) :
    ‖centerMap μ X h u f - g‖ =
      ‖pack hμ hcf.1 (Plane.join 0 X) u (centerInput μ X h f).val -
        (h/u)^d • component hcf.1 d
          (pack hμ hcf.1 (Plane.join 0 X) h (centerInput μ X h f).val)‖ := by
  change ‖(centerMap μ X h u f).val - g.val‖ = _
  rw [centerMap_pack hμ hcf.1 hu, hg, ← map_sub, LinearIsometry.norm_map,
    component_centerInput hμ hcf hd]
  rfl

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (H : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "ν₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "μ₀" => Probe.law η p
local notation "scale₀" => Probe.scale H p

theorem magneticMap_pack (X : Plane.Place) (hh : 0 < h) (hu : 0 < u) (f : Window μ₀ X h) :
    (magneticMap H p ha X h hu f).val = place ν₀ scale₀ (Plane.join 0 X) u
      ((h/u)^Δ • component scale₀ Δ (pack ν₀ scale₀ (Plane.join 0 X) h f.val)).val := by
  rw [magneticMap_apply, magneticCoeff_apply, leg, insertAt, component_magnetic H p ha,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, map_smul,
    smul_smul, smul_smul, Real.div_rpow hh.le hu.le]
  congr 1
  ring

theorem evenMap_pack (X : Plane.Place) (hh : 0 < h) (hu : 0 < u) (f : Window μ₀ X h) :
    (evenMap H p ha X h hu f).val = place ν₀ scale₀ (Plane.join 0 X) u
      ((h/u)^(2*Δ) • component scale₀ (2*Δ)
        (pack ν₀ scale₀ (Plane.join 0 X) h (evenInput ν₀ X h f).val)).val := by
  rw [evenMap_apply, leg, insertAt, evenCoeff_apply, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, map_smul, map_smul, smul_smul,
    Real.div_rpow hh.le hu.le, div_eq_mul_inv, mul_comm]

theorem magneticMap_norm (X : Plane.Place) (hh : 0 < h) (hu : 0 < u) :
    ‖magneticMap H p ha X h hu‖ ≤ (h/u)^Δ := by
  have hk := (Real.rpow_pos_of_pos (div_pos hh hu) Δ).le
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro f
  change ‖(magneticMap H p ha X h hu f).val‖ ≤ _
  rw [magneticMap_pack H p ha X hh hu]
  exact placed_bound ν₀ scale₀ Δ hk f u

theorem evenMap_norm (X : Plane.Place) (hh : 0 < h) (hu : 0 < u) :
    ‖evenMap H p ha X h hu‖ ≤ (h/u)^(2*Δ) := by
  have hk := (Real.rpow_pos_of_pos (div_pos hh hu) (2*Δ)).le
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro f
  change ‖(evenMap H p ha X h hu f).val‖ ≤ _
  rw [evenMap_pack H p ha X hh hu]
  exact (placed_bound ν₀ scale₀ (2*Δ) hk (evenInput ν₀ X h f) u).trans
    (mul_le_mul_of_nonneg_left (evenInput_bound ν₀ X h f) hk)

theorem Cutoff.magneticMap_error (D : Cutoff scale₀ Δ) (X : Plane.Place)
    (hh : 0 < h) (hu : h ≤ u) :
    ‖centerMap μ₀ X h u - magneticMap H p ha X h (hh.trans_le hu)‖ ≤ (h/u)^(Δ + D.gap) := by
  have hu' := hh.trans_le hu
  have hk := (Real.rpow_pos_of_pos (div_pos hh hu') (Δ + D.gap)).le
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro f
  rw [sub_apply, placed_error ν₀ (Probe.conformal H p) (Probe.dimension_pos H) hu'
    f _ (magneticMap_pack H p ha X hh hu' f)]
  exact (D.magnetic_error H p ha hh hu (centerInput μ₀ X h f).property
    (centerInput_mean μ₀ X h f)).trans (mul_le_mul_of_nonneg_left (centerInput_bound μ₀ X h f) hk)

theorem Cutoff.evenMap_error (D : Cutoff scale₀) (X : Plane.Place)
    (hh : 0 < h) (hu : h ≤ u) :
    ‖(centerMap μ₀ X h u).comp (evenInput ν₀ X h) - evenMap H p ha X h (hh.trans_le hu)‖ ≤
      (h/u)^(2*Δ + D.gap) := by
  have hu' := hh.trans_le hu
  have hk := (Real.rpow_pos_of_pos (div_pos hh hu') (2*Δ + D.gap)).le
  have hΔ := Probe.dimension_pos H
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro f
  rw [sub_apply, ContinuousLinearMap.comp_apply, placed_error ν₀ (Probe.conformal H p)
    (mul_pos zero_lt_two hΔ) hu' (evenInput ν₀ X h f) _ (evenMap_pack H p ha X hh hu' f)]
  let g := evenInput ν₀ X h f
  have he := centerInput_even ν₀ g (evenInput_fixed ν₀ X h f)
  exact (D.even_error ν₀ (Probe.conformal H p) hΔ hh hu (centerInput μ₀ X h g).property
    (centerInput_mean μ₀ X h g) he).trans (mul_le_mul_of_nonneg_left
      ((centerInput_bound μ₀ X h g).trans (evenInput_bound ν₀ X h f)) hk)

end StressTensor.IsingIII.EvenPair.Radial
end
