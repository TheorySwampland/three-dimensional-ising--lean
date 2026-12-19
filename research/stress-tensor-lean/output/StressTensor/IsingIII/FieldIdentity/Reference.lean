module

public import StressTensor.IsingIII.FieldIdentity.Component
public import StressTensor.IsingIII.RealTime.Joint.Magnetic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Reference
import StressTensor.Probe.Detection.Main

/-! # The nonzero vacuum shear of the reference joint field -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

/-- The spectral vacuum construction applies to the reference tensor
on its own full smooth domain. -/
theorem original_candidate : Candidate (D.joint M) stressLabel where
  regular := D.joint_regular M
  spectral := ⟨D.wightman M, D.joint_represents M, D.joint_spectral M⟩
  vacuum := D.joint_vacuum M
  magnetic := magnetic_of_original none (fun v _ => D.joint_original M v)
  self _ _ := rfl
  translates a i j := D.joint_translates M a (some (i,j))
  wedge e b i j f hf hs :=
    D.joint_wedge M e b (some (i,j)) (JointField.complexify f)
      (hf.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
      (by rwa [StarCore.magnetic_tsupport])

/-- Identifying the two point conventions uses a real, unit-mass
approximate identity and the physical heat semigroup. -/
theorem original_points : (original_candidate D M).points = bT D M := by
  obtain ⟨f,hf,_,hm,_⟩ := Probe.average_ne (F := fun _ => (1 : ℝ))
    continuous_const one_ne_zero one_pos
  funext i j
  have hu := (original_candidate D M).damped_unit i j hf hm
  have ht := scale_integral_limit hf _ (GNS.continuous_translation R (bT D M i j))
  rw [GNS.translation_zero, one_apply_eq_self, hm, Complex.ofReal_one, one_smul] at ht
  refine tendsto_nhds_unique hu (ht.congr fun r => ?_)
  let g := JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)
  exact (VacuumMap.original_smear D M i j g).symm

/-- A fixed shear component already gives a nonzero compact real
smearing on the vacuum in the original representation. -/
theorem original_shear_ne :
    ∃ f : RealTest, HasCompactSupport ⇑f ∧
      ((D.joint M).act (stressLabel 0 1) (JointField.complexify f) (D.joint M).vacuum).val ≠ 0 := by
  obtain ⟨f,hf,_,hm,_⟩ := Probe.average_ne (F := fun _ => (1 : ℝ))
    continuous_const one_ne_zero one_pos
  have hu := (original_candidate D M).damped_unit 0 1 hf hm
  rw [original_points] at hu
  obtain ⟨r, hr⟩ := (hu.eventually_ne (RadialSpin.Intrinsic.stress_shear_ne D M)).exists
  refine ⟨Diamond.scaleTest 0 (Real.log r) f, scale_compact hf r, fun hz => hr ?_⟩
  rw [hz, map_zero]

theorem original_nonzero :
    ∃ (i j : Fin 3) (f : RealTest), HasCompactSupport ⇑f ∧
      ((D.joint M).act (stressLabel i j) (JointField.complexify f) (D.joint M).vacuum).val ≠ 0 :=
  ⟨0,1,original_shear_ne D M⟩

end StressTensor.IsingIII.FieldIdentity
