module

public import StressTensor.IsingIII.FieldIdentity.Point.Smear
public import StressTensor.IsingIII.FieldIdentity.Shrink.Main
public import StressTensor.IsingIII.RealTime.Joint.Field
public import QFTInfra.WightmanAxiom.JointField
import OSReconstruction.SCV.IdentityTheorem

/-! # A single joint field and its damped vacuum point -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField)
open UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open StressTensor.IsingIII.RealTime.Tube (realPoint timeAxis PointC)
open OSReconstruction
open scoped SchwartzMap

variable {R : WightmanFamily 2}

namespace VacuumMap

/-- The regularity condition on the joint domain already gives the
continuous vector distribution needed for a single vacuum insertion. -/
def ofJoint {Λ : Type*} (J : JointField 2 (GNS.space R) Λ) (hr : J.IsRegular) (l : Λ) :
    VacuumMap R where
  toFun f := (J.act l f J.vacuum).val
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl
  cont := hr.continuous l J.vacuum

theorem ofJoint_apply {Λ : Type*} (J : JointField 2 (GNS.space R) Λ) (hr : J.IsRegular)
    (l : Λ) (f : 𝓢(Point 2, ℂ)) : ofJoint J hr l f = (J.act l f J.vacuum).val := rfl

variable (T : VacuumMap R)

/-- Positive damping produces a smooth vector-valued density. -/
theorem smooth_damped (hT : T.Spectral) (ht : T.Covariant) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ⊤ (fun x : Point 2 => GNS.translation R x (T.damped s)) := by
  let z : Point 2 → PointC := fun x => realPoint x + timeAxis (vertical s)
  have h₀ := axis_mem (z := vertical s) (by simpa [vertical] using hs)
  have hcomp : (fun x => GNS.translation R x (T.damped s)) = T.wave ∘ z :=
    funext fun x => (T.wave_translate hT ht h₀ x).symm
  rw [hcomp]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hg := T.wave_diff.analyticOnNhd_of_finiteDimensional (SCV.tubeDomain_isOpen (forwardConeFlat_isOpen 2 1))
    _ (translate_mem h₀ x)
  have ha : AnalyticAt ℝ T.wave (z x) := hg.restrictScalars
  have hz' : ContDiff ℝ ⊤ realPoint := contDiff_pi.mpr fun i =>
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ⊤ (fun x : Point 2 => x i) by fun_prop)
  have hz : ContDiff ℝ ⊤ z := hz'.add contDiff_const
  exact ha.contDiffAt.comp x hz.contDiffAt

/-- A single compact real test, with arbitrary sign and mass, detects
the damped point by shrinking continuously to the origin. -/
theorem damped_limit (hT : T.Spectral) (ht : T.Covariant) {s : ℝ} (hs : 0 < s)
    {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Tendsto (fun r : ℝ => (timeHeat R).T s
      (T (complexify (Diamond.scaleTest 0 (Real.log r) f))))
      (𝓝[>] 0) (𝓝 (((∫ x, f x : ℝ) : ℂ) • T.damped s)) := by
  have he := scale_integral_limit hf _ (GNS.continuous_translation R (T.damped s))
  rw [GNS.translation_zero, one_apply_eq_self] at he
  refine he.congr fun r => ?_
  have hco : HasCompactSupport (⇑(complexify (Diamond.scaleTest 0 (Real.log r) f))) :=
    (scale_compact hf r).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  rw [T.smear hT ht hs _ hco]
  rfl

theorem damped_unit (hT : T.Spectral) (ht : T.Covariant) {s : ℝ} (hs : 0 < s)
    {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (h₁ : ∫ x, f x = 1) :
    Tendsto (fun r : ℝ => (timeHeat R).T s
      (T (complexify (Diamond.scaleTest 0 (Real.log r) f)))) (𝓝[>] 0) (𝓝 (T.damped s)) := by
  simpa only [h₁, Complex.ofReal_one, one_smul] using T.damped_limit hT ht hs hf

end VacuumMap

end StressTensor.IsingIII.FieldIdentity
