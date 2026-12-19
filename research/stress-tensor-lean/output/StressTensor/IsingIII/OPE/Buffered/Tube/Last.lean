module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Insertion
public import StressTensor.IsingIII.OPE.Buffered.Tube.Original

/-! A magnetic prefix tests any last tensor in the common Hilbert
space. One anchor works for all components, with no Wick phase on
the unconverted matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open QFTInfra.WightmanAxiom.JointField (TensorLabel)
open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Candidate
  (place observed Event anchor assemble_mem wick_mem)
open StressTensor.IsingIII.FieldIdentity (VacuumMap)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    {Label : Type*} {J : JointField 2 (GNS.space R) Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W)
    (hs : JointSpectralSupport W) {σ : Label}
    (hσ : ∀ v : List RealTest, J.vector (v.map fun f => (σ, JointField.complexify f)) =
      GNS.vector R v) (hreal : J.adjoint σ = σ)
    {S : TensorLabel 2 Label} {F : RealTime.Candidate.Word (n+1)}
    (hB : ∀ i j, UniqueCFT.Tube.Boundary (F i j) (observed W σ S n i j))

include hW hs hσ hreal hB in
theorem last_at (Y : Config 2 n) (hm : StrictMono fun k => -(Y k 0))
    (hp : ∀ k, 1 < -(Y k 0)) {a : Event} (ha : place (wickRotate (-Y)) a ∈ forwardTube 2 (n+1))
    (i j : Fin 3) :
    ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0),
      (VacuumMap.ofJoint J hJ (S i j)).damped 1⟫_ℂ = F i j (place (wickRotate (-Y)) a) := by
  exact (congrArg (fun x => ⟪x,(VacuumMap.ofJoint J hJ (S i j)).damped 1⟫_ℂ)
    (magnetic_label h hJ hW hσ (reflectedPrefix_ordered hm hp))).trans
      (last_point hJ hW hs hreal hB hm hp ha i j)

include hW hs hσ hreal hB in
theorem last_reading (Y : Config 2 n) (hm : StrictMono fun k => -(Y k 0))
    (hp : ∀ k, 1 < -(Y k 0)) :
    ∃ a, place (wickRotate (-Y)) a ∈ forwardTube 2 (n+1) ∧ ∀ i j,
      ⟪Magnetic.vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0),
        (VacuumMap.ofJoint J hJ (S i j)).damped 1⟫_ℂ = F i j (place (wickRotate (-Y)) a) := by
  have ha := assemble_mem (wick_mem hm (fun k => one_pos.trans (hp k)))
  exact ⟨anchor (wickRotate (-Y)),ha,last_at h hJ hW hs hσ hreal hB Y hm hp ha⟩

#check @last_at
#print axioms last_at
#check @last_reading
#print axioms last_reading

end StressTensor.IsingIII.OPE.Buffered.Tube
end
