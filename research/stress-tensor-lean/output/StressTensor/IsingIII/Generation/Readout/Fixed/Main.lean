module

public import StressTensor.IsingIII.RealTime.Detection
import StressTensor.IsingIII.RealTime.Chain.Product
import StressTensor.IsingIII.FieldIdentity.Point.Actual
import UniqueCFT.Conformal.Radial.EvenMean
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A bounded operator fixing the damped stress windows fixes every
spatial translate of the damped point. The degree-three sphere mode
has zero mean, so the resulting vector is orthogonal to the vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout.Fixed

open MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_foot)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.FieldIdentity.VacuumMap (orbit orbit_integrable original_smear)
open scoped InnerProductSpace SchwartzMap ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

/-- Test the translated orbit against every compact real test, then
use continuity to recover its value at each individual point. -/
private theorem fixed_orbit {P : GNS.space R →L[ℂ] GNS.space R} {v : GNS.space R}
    (hp : ∀ f : 𝓢(Point 2, ℂ), P (orbit R f v) = orbit R f v) (x : Point 2) :
    P (GNS.translation R x v) = GNS.translation R x v := by
  let F : Point 2 → GNS.space R := fun y => GNS.translation R y v
  have hF : Continuous F := GNS.continuous_translation R v
  have hP := P.continuous.comp hF
  have he : P ∘ F =ᵐ[volume] F := by
    apply ae_eq_of_integral_contDiff_smul_eq hP.locallyIntegrable hF.locallyIntegrable
    intro g hg hc
    let f := Oscillation.complexify (hc.toSchwartzMap hg)
    have hf (y : Point 2) : f y = (g y : ℂ) := rfl
    have hi : Integrable (fun y => f y • F y) volume := orbit_integrable f v
    have e : P (∫ y, f y • F y) = ∫ y, f y • F y := hp f
    rw [← P.integral_comp_comm hi] at e
    simp_rw [map_smul] at e
    simpa only [Function.comp_apply, hf, Complex.coe_smul] using e
  exact congrFun (Measure.eq_of_ae_eq he hP hF) x

/-- The exterior projection leaves the constant one vector fixed. -/
private theorem cube_mean (η : FieldLaw) (v : Radial.Ambient η) :
    (∫ ω, Shear.cube 1 v ω ∂η.toMeasure) = ∫ ω, v ω ∂η.toMeasure := by
  have hc : Lp.const 2 η.toMeasure (1 : ℝ) ∈
      KernelScale.space η {q : Point 2 | 1 < ‖q‖} :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 η.toMeasure (1 : ℝ)).symm)
  rw [Signed.integral_vector, Signed.integral_vector, Shear.cube,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hc]

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

private theorem unit_mean (A : Tensor) :
    (∫ ω, D.data.stress (join 0 0) 1 A ω ∂(Probe.law μ p).toMeasure) = 0 := by
  have h₀ : join 0 0 = 0 := join_foot (0 : Point 2)
  simp only [h₀, Source.data, RadialSpin.data, Radial.shiftLp_zero, cube_mean,
    Shear.profile, one_pow, inv_one, Real.log_one, neg_zero, Radial.move_zero, one_smul]
  exact (D.tensor.mode A).mean_zero (by norm_num)

/-- Centering holds for all components without choosing a lattice realization. -/
theorem orthogonal (i j : Fin 3) : ⟪bT D M i j, GNS.vacuum R⟫_ℂ = 0 := by
  rw [← inner_conj_symm, bT, D.gap_inner,
    D.bare_eq M _ _ one_pos one_pos one_pos (le_min le_rfl le_rfl),
    Chain.segment_vacuum, unit_mean]
  simp

/-- The smeared fixed-point property suffices for a centered point
vector at an arbitrary location on the plane. -/
theorem point (Z : Place) {P : GNS.space R →L[ℂ] GNS.space R}
    (hP : ∀ f : 𝓢(Point 2, ℂ), P ((timeHeat R).T 1 (D.stress M 0 0 f (GNS.vacuum R))) =
      (timeHeat R).T 1 (D.stress M 0 0 f (GNS.vacuum R))) :
    P (D.gap M Z 0 0 one_pos one_pos (GNS.vacuum R)) =
      D.gap M Z 0 0 one_pos one_pos (GNS.vacuum R) ∧
    ⟪D.gap M Z 0 0 one_pos one_pos (GNS.vacuum R), GNS.vacuum R⟫_ℂ = 0 := by
  rw [← bT_space]
  constructor
  · refine fixed_orbit (fun f => ?_) _
    rw [← original_smear]
    exact hP f
  have he := GNS.inner_translation R (join 0 Z) (bT D M 0 0) (GNS.vacuum R)
  rw [GNS.translation_vacuum] at he
  exact he.trans (orthogonal D M 0 0)

end StressTensor.IsingIII.Generation.Readout.Fixed
end
