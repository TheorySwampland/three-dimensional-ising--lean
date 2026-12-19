module

public import StressTensor.IsingIII.RealTime.Chain.Trace.Exchange
public import StressTensor.IsingIII.RealTime.Chain.Matrix
public import StressTensor.IsingIII.RealTime.Integral
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Test
import UniqueCFT.Conformal.Modular.Locality.TranslateZero

/-! Identification on the positive heat range. The real-time field is
formed from the physical band matrices, then compared on the original
GNS space with the Wick reconstruction from a thin plane trace. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Profile Reading sectionAt section_mem
  continuous_join join_shift)
open UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology
open UniqueCFT.Entropy.Kosaki
open scoped ENNReal
open StressTensor.IsingIII.RealTime.Oscillation (complexify complexify_apply)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)
    {s t : ℝ} {f : RealTest}

abbrev sharpSmear (f : RealTest) :=
  smear (evolution M.S) ((sharpReading h p ha).field
    (Wick.identification (tangent h p ha) M.reconstruction) f)

theorem magnetic_compression (hs : 0 < s) (ht : 0 < t) :
    (magneticMatrix h ha M).Compression s t (fun y => magnetic h ha M y hs ht) :=
  fun y m n => magneticMatrix_heat h ha M y m n hs ht

theorem magnetic_integral (f : RealTest) (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, magneticField h ha M (complexify f) ((timeHeat R).T t η)⟫_ℂ =
      ∫ u : ℝ, ∫ y : Place, (f (join u y) : ℂ) * ⟪(evolution R).U (-u) ξ,
        magnetic h ha M y hs ht ((evolution R).U (-u) η)⟫_ℂ := by
  have hx : Smooth R ((timeHeat R).T s ξ) := smooth_heat (spectrum R) hs ξ
  have hy : Smooth R ((timeHeat R).T t η) := smooth_heat (spectrum R) ht η
  let P := magneticMatrix h ha M
  rw [magneticField, P.field_prod (complexify f) hx hy,
    integral_prod_symm _ (P.wave_integrable (complexify f) hx hy)]
  simp_rw [P.wave_heat hs ht _ (magnetic_compression h ha M hs ht), complexify_apply]

theorem magnetic_damped_inner (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hs : 0 < s) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, magneticField h ha M (complexify f) ((timeHeat R).T t η)⟫_ℂ =
      (Joint.probeScale μ p : ℂ) * ⟪(timeHeat M.S).T s (M.J ξ),
        sharpSmear h ha M f ((timeHeat M.S).T t (M.J η))⟫_ℂ := by
  let D := Wick.traceProfile (tangent h p ha)
  obtain ⟨S⟩ := (D.spatial M.reconstruction).exists_slice hf
  have hi : Integrable (evolved (evolution M.S)
      ((sharpReading h p ha).field (Wick.identification (tangent h p ha) M.reconstruction) f)
      ((timeHeat M.S).T t (M.J η))) :=
    S.integrable (mem_core (timeHeat M.S) ht.1 (M.J η))
  rw [magnetic_integral h ha M f hs ht.1, sharpSmear, smear, ← integral_inner hi,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only [evolved]
  rw [Band.time_inner, ← (timeHeat M.S).commute s hs.le,
    ← (timeHeat M.S).commute t ht.1.le, ← M.time, ← M.time]
  exact (magnetic_spatial h ha M hf u hs ht
    ((evolution R).U (-u) ξ) ((evolution R).U (-u) η)).symm

theorem magnetic_damped (hf : HasCompactSupport (f : Point 2 → ℝ))
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (η : GNS.space R) :
    M.J (magneticField h ha M (complexify f) ((timeHeat R).T t η)) =
      (Joint.probeScale μ p : ℂ) • sharpSmear h ha M f ((timeHeat M.S).T t (M.J η)) := by
  apply sub_eq_zero.mp
  apply Wick.timeHeat_total one_pos
  intro ξ
  obtain ⟨x, rfl⟩ := M.J.surjective ξ
  rw [← inner_conj_symm, inner_sub_right, inner_smul_right, ← M.heat zero_le_one,
    LinearIsometryEquiv.inner_map_map, M.heat zero_le_one,
    magnetic_damped_inner h ha M hf one_pos ht, sub_self, map_zero]

end StressTensor.IsingIII.RealTime.Chain
end
