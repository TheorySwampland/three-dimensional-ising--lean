module

public import UniqueCFT.Model.Loop.OuterRecord
public import UniqueCFT.Model.Loop.GateWindow
public import UniqueCFT.Model.Loop.ContactDistance

/-! All preliminary records at the central component of a cut are
at positive distance from it. One outer approximation proof handles
the individual mark, the pair, and both orders of prior records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Narrow Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Sweep.Curve.Gate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure JointRecord (M D : Set ℂ → VonNeumannAlgebra H) (g : Gate) : Prop where
  joint : Exact M g.joint
  first : MixedExact M D g.joint (g.mark false)
  both : MixedExact M D g.joint g.marks
  priorCut : ∀ i, MixedExact M D g.joint (g.priorCut i)
  priorGuard : ∀ i, MixedExact M D g.joint (g.priorGuard i)

end Entropy.Sweep.Curve.Gate

namespace GNS

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    {g : Gate} {P : Set ℂ}

theorem joint_record (hg : g.Cuts P) (hs : CurveCover g.seam) (hb : g.Regions)
    (hu : ∀ i, Bornology.IsBounded (g.inner.wing i))
    (hw : ∀ k < g.inner.count, Windows (g.inner.base k)
      (g.inner.piece false k) (g.inner.piece true k))
    (he : ∀ k < g.inner.count, OuterAlgebra (planeNet (completedGround hμ hR).net)
      (g.inner.base k)) (hn : 0 < g.inner.count) :
    Gate.JointRecord (planeNet (completedGround hμ hR).net) (diagonal hμ hR) g.inner := by
  have ht : g.inner.Bounded := ⟨hb.inner,g.open_inner,hu⟩
  have hf := hg.inner.joint_outer (hb.boundary hs) (completed_local hμ hR)
    (completed_cover hμ hR 1) hw he hn
  have hr (A : Set ℂ) (ha : Region A)
      (hd : Disjoint (closure A) (closure g.inner.joint)) :=
    outer_record hμ hR hf ha.isOpen ht.joint.curve ha.curve hd.symm
  exact ⟨outer_exact (hf.regular (completed_local hμ hR) (completed_cover hμ hR 1)),
    hr _ (ht.mark false) (hg.mark_joint hs hb false),
    hr _ ht.marks (hg.marks_joint hs hb),
    fun i => hr _ (ht.priorCut i) (hg.priorCut_joint hs hb i),
    fun i => hr _ (ht.priorGuard i) (hg.priorGuard_joint hs hb i)⟩

end GNS
end UniqueCFT
end
