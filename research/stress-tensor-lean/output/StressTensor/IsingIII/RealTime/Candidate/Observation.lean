module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import StressTensor.IsingIII.RealTime.Candidate.Joint
public import StressTensor.IsingIII.OPE.Buffered.Tube.Last
public import StressTensor.IsingIII.FieldIdentity.Candidate
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Basic

/-! Scalar identities for the actual magnetic prefix and the candidate's
own damped vacuum vector. The covariant rotations come from the ordinary
real Lorentz group. No energy estimate on the candidate is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {S : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (IsTensorField)
open StressTensor.IsingIII.RadialSpin.Intrinsic (ScalarLaw box box_time box_strictMono observation)
open StressTensor.IsingIII.FieldIdentity (VacuumMap)
open StressTensor.IsingIII.OPE.Buffered.Magnetic (vector)
open StressTensor.IsingIII.OPE.Buffered.Tube (point joint_boundary last_reading)

theorem scalar_law (h : IsMagneticCFTLimit ν z μ R Δ) (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v) :
    ScalarLaw box (observation h (fun i j => (VacuumMap.ofJoint J hY.regular (S i j)).damped 1)) := by
  let B := fun i j => (VacuumMap.ofJoint J hY.regular (S i j)).damped 1
  have law : VacuumLaw J σ S := ⟨hY.conservation, hY.translation, hY.lorentz⟩
  have ht (n : ℕ) (Y : Config 2 n) (hy : Y ∈ RadialSpin.Intrinsic.box n) :
      ScalarAt (fun i j X => observation h B i j X) Y := by
    let W : Word (n+1) := fun i j => point (V (n+1) (labels σ S n i j))
    have hB : ∀ i j, UniqueCFT.Tube.Boundary (W i j) (observed V σ S n i j) :=
      fun i j => joint_boundary hY.spectral _ (labels σ S n i j)
    refine law.reading hY.represents hB (vector h) B ?_ Y (box_strictMono hy) (box_time hy)
    intro X hX hp
    exact last_reading h hY.regular hY.represents hY.spectral hm hY.scalar hB X hX
      (fun k => one_lt_two.trans (hp k))
  exact ⟨fun n Y hy => (ht n Y hy).symmetric, fun n Y hy => (ht n Y hy).trace,
    fun n Y hy => (ht n Y hy).rotate, fun n Y hy => (ht n Y hy).divergence⟩

theorem candidate_law (h : IsMagneticCFTLimit ν z μ R Δ) (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v) (s : FieldIdentity.Candidate J S) :
    ScalarLaw box (observation h s.points) :=
  scalar_law h hY hm

end StressTensor.IsingIII.RealTime.Candidate
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Candidate.scalar_law
#check @StressTensor.IsingIII.RealTime.Candidate.candidate_law

#print axioms StressTensor.IsingIII.RealTime.Candidate.scalar_law
#print axioms StressTensor.IsingIII.RealTime.Candidate.candidate_law
