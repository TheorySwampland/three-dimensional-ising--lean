module

public import StressTensor.IsingIII.FieldIdentity.Forward

/-! # The complex tensor sum on the local magnetic word core -/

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
    (F : ComplexWindow) {O : Set (Point 2)}

/-- The common magnetic words form a graph core for the complex sum.
The right hand side is evaluated before any graph closure. -/
theorem complex_word_graph (ho : IsOpen O) (hn : O.Nonempty) :
    ((D.joint M).smearTensor stressLabel F).closure.graph =
      (Submodule.span ℂ {q | ∃ v, LocalWord O v ∧
        q = (GNS.vector R v, ∑ k : Index, D.stress M k.1 k.2 (F k)
          (GNS.vector R v))}).topologicalClosure := by
  change (smearOp (D.joint M) stressLabel F).closure.graph = _
  have hc := smearOp_closable (D.joint_regular M) (S := stressLabel) (fun _ _ => rfl) F
  refine (graph_from_words hc (original_approx D M F ho hn)
    (fun v => ∑ k : Index, D.stress M k.1 k.2 (F k) (GNS.vector R v)) ?_).1
  intro v _
  let x : (smearOp (D.joint M) stressLabel F).domain :=
    ⟨GNS.vector R v, GNS.vector_smooth R Diamond.time v⟩
  exact (smearOp (D.joint M) stressLabel F).mem_graph_iff.mpr ⟨x,rfl,
    smearOp_apply (J := D.joint M) (S := stressLabel) F x⟩

theorem complex_hasCore (ho : IsOpen O) (hn : O.Nonempty) :
    ((D.joint M).smearTensor stressLabel F).closure.HasCore (polynomial R O) :=
  (original_approx D M F ho hn).core
    (smearOp_closable (D.joint_regular M) (fun _ _ => rfl) F) (polynomial_le_domain R O)

end StressTensor.IsingIII.FieldIdentity
