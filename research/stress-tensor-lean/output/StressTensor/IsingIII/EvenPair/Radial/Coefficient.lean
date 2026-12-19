module

public import StressTensor.IsingIII.EvenPair.Radial.Center
import Mathlib.Tactic.Ring

/-! The coefficients below are taken at the input radius. Changing the
outer radius changes only the representative of each homogeneous leg. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open UniqueCFT.Radial UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Odd (magnet insertAt insert_inside)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d u : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

theorem pack_vacuum (X : Plane.Place) (h : ℝ) :
    pack hμ hs (Plane.join 0 X) h (vacuum μ).val = vacuum μ := by
  rw [pack_apply]
  change (sphere μ).orthogonalProjectionOnto (vacuum μ).val = vacuum μ
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (vacuum μ).property)

theorem component_centerInput {X : Plane.Place} {h : ℝ} (hd : 0 < d) (f : Window μ X h) :
    component hcf.1 d (pack hμ hcf.1 (Plane.join 0 X) h (centerInput μ X h f).val) =
      component hcf.1 d (pack hμ hcf.1 (Plane.join 0 X) h f.val) := by
  rw [centerInput_apply, map_sub, map_smul, pack_vacuum, map_sub, map_smul,
    component_other hμ hcf (vacuum_mode hμ hcf) hd.ne', smul_zero, sub_zero]

/-- Homogeneous placement in the local space of an output ball. -/
def legMap (d : ℝ) (X : Plane.Place) (hu : 0 < u) : Space μ →L[ℝ] Window μ X u :=
  ((u^d)⁻¹ • (place hμ hs (Plane.join 0 X) u).toContinuousLinearMap.comp
    (sphere μ).subtypeL).codRestrict _ (fun v => insert_inside hμ hs d v _ hu)

theorem legMap_apply (d : ℝ) (X : Plane.Place) (hu : 0 < u) (v : Space μ) :
    (legMap hμ hs d X hu v).val = insertAt hμ hs d v (Plane.join 0 X) u := rfl

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (H : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    (X : Plane.Place) (h : ℝ)

local notation "ν₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "μ₀" => Probe.law η p

def magneticCoeff : Window μ₀ X h →L[ℝ] ℝ :=
  (h^Δ / ‖magnet H p‖^2) • (innerSL ℝ (magnet H p)).comp
    ((pack ν₀ (Probe.scale H p) (Plane.join 0 X) h).comp (Window μ₀ X h).subtypeL)

theorem magneticCoeff_apply (f : Window μ₀ X h) :
    magneticCoeff H p ha X h f =
      h^Δ * (⟪pack ν₀ (Probe.scale H p) (Plane.join 0 X) h f.val, magnet H p⟫ /
        ‖magnet H p‖^2) := by
  change h^Δ / ‖magnet H p‖^2 *
    ⟪magnet H p, pack ν₀ (Probe.scale H p) (Plane.join 0 X) h f.val⟫ = _
  rw [real_inner_comm]
  ring

def evenCoeff : Window μ₀ X h →L[ℝ] level (Probe.scale H p) (2*Δ) :=
  h^(2*Δ) •
    ((component (Probe.scale H p) (2*Δ)).comp
      ((pack ν₀ (Probe.scale H p) (Plane.join 0 X) h).comp
        ((Window μ₀ X h).subtypeL.comp (evenInput ν₀ X h)))).codRestrict _
          (fun _ => (mem_level_iff ν₀ (Probe.conformal H p)).mpr
            (component_mode ν₀ (Probe.conformal H p) (2*Δ) _))

theorem evenCoeff_apply (f : Window μ₀ X h) :
    (evenCoeff H p ha X h f).val = h^(2*Δ) • component (Probe.scale H p) (2*Δ)
      (pack ν₀ (Probe.scale H p) (Plane.join 0 X) h (evenInput ν₀ X h f).val) := rfl

def magneticMap (hu : 0 < u) : Window μ₀ X h →L[ℝ] Window μ₀ X u :=
  (magneticCoeff H p ha X h).smulRight
    (legMap ν₀ (Probe.scale H p) Δ X hu (magnet H p))

theorem magneticMap_apply (hu : 0 < u) (f : Window μ₀ X h) :
    (magneticMap H p ha X h hu f).val =
      magneticCoeff H p ha X h f • leg ν₀ (Probe.scale H p) Δ (magnet H p) X u := rfl

def evenMap (hu : 0 < u) : Window μ₀ X h →L[ℝ] Window μ₀ X u :=
  (legMap ν₀ (Probe.scale H p) (2*Δ) X hu).comp
    ((level (Probe.scale H p) (2*Δ)).subtypeL.comp (evenCoeff H p ha X h))

theorem evenMap_apply (hu : 0 < u) (f : Window μ₀ X h) :
    (evenMap H p ha X h hu f).val =
      leg ν₀ (Probe.scale H p) (2*Δ) (evenCoeff H p ha X h f).val X u := rfl

end StressTensor.IsingIII.EvenPair.Radial
end
