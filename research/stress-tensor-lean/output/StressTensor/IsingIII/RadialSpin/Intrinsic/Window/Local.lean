module

public import StressTensor.IsingIII.QuarterTurn.Transport
public import StressTensor.IsingIII.DoubleCone.Region.Domain
public import StressTensor.IsingIII.RealTime.Schur.Vacuum
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
import StressTensor.IsingIII.FieldIdentity.Pairing
import StressTensor.IsingIII.StarCore.Magnetic.Basic
import StressTensor.Shear.Detect.Vanishing
import StressTensor.Shear.Fusion.Probe

/-! From a Hermitian component of a regular joint field to the actual
quarter-turn domain. Only the physical magnetic algebra is transported.
The test can be chosen inside any prescribed neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (RealAffiliatedOn)
open QuarterTurn (toSphere)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- A unit-mass real window with its closed support in the given set. -/
theorem unit_window {O : Set (Point 2)} (ho : IsOpen O) (hz : (0 : Point 2) ∈ O) :
    ∃ f : RealTest, Edge.Supported O f ∧ (∫ x, f x) = 1 := by
  obtain ⟨f, hf⟩ := Shear.Fusion.exists_pinches 0
  obtain ⟨k, hk, hb⟩ := ((Shear.Detect.eventually_supported hf ho hz).and (hf 1 one_pos)).exists
  exact ⟨f k, hk, hb.mass⟩

open RealTime.Schur (SymmetricGraph)

variable {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {l : Λ}
    {O : Set (Point 2)} {M : VonNeumannAlgebra (GNS.space R)} {f : RealTest}

/-- The graph is the closed graph of the original joint-domain letter. -/
theorem joint_graph (hr : J.IsRegular) (hs : J.adjoint l = l)
    (hl : RealAffiliatedOn J l O M) (hf : Edge.Supported O f) :
    SymmetricGraph (SymmetricGraph.graph (J.letterOp (l, JointField.complexify f)).closure) ∧
    SymmetricGraph.Affiliated
      (SymmetricGraph.graph (J.letterOp (l, JointField.complexify f)).closure) M := by
  let A := J.letterOp (l, JointField.complexify f)
  have ha := hl f hf.1 hf.2
  have hd : Dense (A.domain : Set (GNS.space R)) := hr.dense
  have he : A.IsFormalAdjoint A := by
    intro x y
    have hm := hr.adjoint l (JointField.complexify f) x y
    rw [hs, StarCore.magnetic_real] at hm
    exact hm
  have hc : A.closure.IsFormalAdjoint A.closure :=
    FieldIdentity.formal_closure_left (FieldIdentity.formal_closure_left he ha.1).symm ha.1
  exact ⟨SymmetricGraph.of_operator ha.1.closure_isClosed (hd.mono A.le_closure.1) hc,
    (StarCore.isAffiliated_iff_graph ha.1).mp ha⟩

/-- An algebra inclusion for the magnetic chart suffices. There is no
action of that chart on the field itself in this statement. -/
theorem joint_domain
    (hM : Geometry.Wedge.conjugate (DoubleCone.Vh h) M ≤ Modular.Bisognano.right R)
    (hr : J.IsRegular) (hv : J.vacuum.val = GNS.vacuum R) (hs : J.adjoint l = l)
    (hl : RealAffiliatedOn J l O M) (hf : Edge.Supported O f) :
    ∃ hx : (J.act l (JointField.complexify f) J.vacuum).val ∈ (toSphere h p ha).domain,
      ‖toSphere h p ha ⟨_, hx⟩‖ ≤ ‖(J.act l (JointField.complexify f) J.vacuum).val‖ := by
  obtain ⟨hg, ha'⟩ := joint_graph hr hs hl hf
  refine QuarterTurn.affiliated_domain h p ha hM hg ha' ?_
  rw [← hv]
  exact StarCore.letterOp_mem J (l, JointField.complexify f) J.vacuum

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
