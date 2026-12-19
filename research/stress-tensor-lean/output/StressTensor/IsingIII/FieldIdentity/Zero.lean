module

public import StressTensor.IsingIII.FieldIdentity.Main

/-! # Vanishing point detections give the everywhere-defined zero operator -/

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

variable (s : Candidate J S) (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

/-- Scaling an operator by zero retains the original domain until the
graph is closed. For a dense domain the closure acts on the whole space. -/
theorem zero_scale_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →ₗ.[ℂ] E) (hd : Dense (A.domain : Set E)) :
    ((0 : ℂ) • A).closure = 0 := by
  let B := (0 : ℂ) • A
  have hB (x : A.domain) : B x = 0 := zero_smul ℂ (A x)
  have hz (x : E) : (x, (0 : E)) ∈ B.graph.topologicalClosure := by
    refine hd.induction (P := fun y => (y, (0 : E)) ∈ B.graph.topologicalClosure) ?_
      (B.graph.isClosed_topologicalClosure.preimage (continuous_id.prodMk continuous_const)) x
    intro y hy
    exact B.graph.le_topologicalClosure (B.mem_graph_iff.mpr ⟨⟨y,hy⟩,rfl,hB _⟩)
  have hl : B.graph.topologicalClosure ≤ (0 : E →ₗ.[ℂ] E).graph := by
    have hc : IsClosed {p : E × E | p.2 = 0} := isClosed_eq continuous_snd continuous_const
    have he : B.graph.topologicalClosure ≤ (LinearMap.snd ℂ E E).ker := by
      apply hc.closure_subset_iff.mpr
      intro p hp
      obtain ⟨x,rfl⟩ := B.mem_graph_iff'.mp hp
      exact hB x
    intro p hp
    have hp' : p.2 = 0 := he hp
    exact (0 : E →ₗ.[ℂ] E).mem_graph_iff.mpr ⟨⟨p.1, Submodule.mem_top⟩,rfl,hp'.symm⟩
  have he : B.graph.topologicalClosure = (0 : E →ₗ.[ℂ] E).graph := by
    refine le_antisymm hl ?_
    intro p hp
    obtain ⟨x,rfl⟩ := (0 : E →ₗ.[ℂ] E).mem_graph_iff'.mp hp
    exact hz x
  have hb : B.IsClosable := ⟨0,he⟩
  exact LinearPMap.eq_of_eq_graph (hb.graph_closure_eq_closure_graph.symm.trans he)

theorem Candidate.zero_closure (hd : Detects h s.points (bT D M) 0)
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    (smearOp J S f).closure = 0 := by
  have hr : Detects h s.points (bT D M) ((0 : ℝ) : ℂ) := by simpa using hd
  rw [s.closure_eq D M hr hf, Complex.ofReal_zero]
  exact zero_scale_closure _ (domain_dense R)

end StressTensor.IsingIII.FieldIdentity
