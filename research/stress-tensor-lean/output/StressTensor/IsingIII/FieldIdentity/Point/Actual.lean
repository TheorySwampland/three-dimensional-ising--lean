module

public import StressTensor.IsingIII.FieldIdentity.Point.Limit
public import StressTensor.IsingIII.OPE.Buffered.Tube.Single
public import StressTensor.IsingIII.RealTime.Detection
import Mathlib.MeasureTheory.Integral.Prod

/-! # Damped and undamped vacuum insertions of actual joint fields -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot foot_join)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {W : JointDistribution 2 Λ}

namespace VacuumMap

theorem ofJoint_spectral (hr : J.IsRegular) (hw : J.Represents W) (hs : JointSpectralSupport W)
    (l : Λ) : (ofJoint J hr l).Spectral :=
  OPE.Buffered.Tube.single_support hr hw hs l _ (ofJoint_apply J hr l)

theorem joint_shrink (hr : J.IsRegular) (hw : J.Represents W) (hs : JointSpectralSupport W)
    (l : Λ) (ht : (ofJoint J hr l).Covariant) {s : ℝ} (hpos : 0 < s)
    {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (hm : ∫ x, f x = 1) :
    Tendsto (fun r : ℝ => (timeHeat R).T s
      (J.act l (complexify (Diamond.scaleTest 0 (Real.log r) f)) J.vacuum).val)
      (𝓝[>] 0) (𝓝 ((ofJoint J hr l).damped s)) :=
  (ofJoint J hr l).damped_unit (ofJoint_spectral hr hw hs l) ht hpos hf hm

/-- The spacetime and iterated time-space versions use the same
Lebesgue measure, including the unit choice for the damping time. -/
theorem orbit_inner (ξ x : GNS.space R) (f : 𝓢(Point 2, ℂ)) :
    ⟪ξ, orbit R f x⟫_ℂ =
      ∫ y : Place, ∫ t : ℝ, f (join t y) *
        ⟪ξ, (evolution R).U t (GNS.translation R (join 0 y) x)⟫_ℂ := by
  let F : Point 2 → ℂ := fun q => f q * ⟪ξ, GNS.translation R q x⟫_ℂ
  have hi : Integrable F volume := by
    have hi' := (orbit_integrable f x).const_inner (𝕜 := ℂ) ξ
    simpa only [F, inner_smul_right] using hi'
  have he : ⟪ξ, orbit R f x⟫_ℂ = ∫ q, F q := by
    change ⟪ξ, ∫ q, f q • GNS.translation R q x⟫_ℂ = _
    rw [← integral_inner (orbit_integrable f x)]
    simp only [F, inner_smul_right]
  refine he.trans ((Oscillation.pack_volume.integral_comp' F).symm.trans
    ((integral_prod _ (Oscillation.pack_volume.integrable_comp_of_integrable hi)).trans ?_))
  refine integral_congr_ae (Eventually.of_forall fun y =>
    integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only [Function.comp_apply, Oscillation.pack_apply, F]
  rw [PointMatrix.split_translation R (join t y), foot_join, join_zero]

theorem original_smear (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) :
    (timeHeat R).T 1 (D.stress M i j f (GNS.vacuum R)) = orbit R f (bT D M i j) := by
  apply ext_inner_left ℂ
  intro ξ
  rw [bT_window, orbit_inner]

/-- Equality of positive-time point vectors implies equality of the
original undamped compact smears on the vacuum. -/
theorem compare_stress (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    (T : VacuumMap R) (hs : T.Spectral) (ht : T.Covariant) (i j : Fin 3)
    {c : ℂ} (he : T.damped 1 = c • bT D M i j) {f : 𝓢(Point 2, ℂ)}
    (hf : HasCompactSupport (⇑f)) :
    T f = c • D.stress M i j f (GNS.vacuum R) := by
  apply Band.heat_injective (spectrum R) zero_le_one
  change (timeHeat R).T 1 (T f) = (timeHeat R).T 1 (c • D.stress M i j f (GNS.vacuum R))
  rw [heat_smul, original_smear, T.smear hs ht one_pos f hf, he]
  exact map_smul (orbit R f) c _

end VacuumMap

end StressTensor.IsingIII.FieldIdentity
