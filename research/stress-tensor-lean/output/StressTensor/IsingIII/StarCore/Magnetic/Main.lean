module

public import StressTensor.IsingIII.StarCore.Magnetic.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import StressTensor.IsingIII.RealTime.Chain.Adjoint

/-! The graph of a real magnetic letter on the joint domain is determined
by the original vacuum words. Containment in the original closed graph
uses the magnetic adjoint criterion. The reverse containment uses only
the action of the letter on words and closedness. -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {Label : Type*} {R : WightmanFamily 2}
    {J : JointField 2 (GNS.space R) Label} {σ : Label}

/-- Each generating magnetic pair belongs to the graph of the joint letter. -/
theorem Magnetic.pair (hm : Magnetic J σ) (f : RealTest) (v : List RealTest) :
    Edge.letterPair R f v ∈ SymmetricGraph.graph (J.letterOp (magneticLetter σ f)).closure := by
  have ht := letterOp_mem J (magneticLetter σ f) (J.word (magneticWord σ v) J.vacuum)
  change Double.pair (J.vector (magneticWord σ v))
    (J.act σ (JointField.complexify f) (J.word (magneticWord σ v) J.vacuum)).val ∈ _ at ht
  rw [hm.2 v, hm.cons f v] at ht
  exact ht

/-- The same pair tests the adjoint relation of the entire joint-domain closure. -/
theorem Magnetic.adjoint_pair (hm : Magnetic J σ) (hJ : J.IsRegular)
    (f : RealTest) (v : List RealTest) :
    Edge.letterPair R f v ∈
      adjointGraph (SymmetricGraph.graph (J.letterOp (magneticLetter σ f)).closure) := by
  have ht := letterOp_mem_adjoint hJ (magneticLetter σ f) (J.word (magneticWord σ v) J.vacuum)
  change Double.pair (J.vector (magneticWord σ v))
    (J.act (J.adjoint σ) (JointField.conjugate (JointField.complexify f))
      (J.word (magneticWord σ v) J.vacuum)).val ∈ _ at ht
  rw [hm.1, magnetic_real, hm.2 v, hm.cons f v] at ht
  exact ht

/-- The inclusion from word vectors holds even for noncompact real tests. -/
theorem Magnetic.graph_le (hm : Magnetic J σ) (hJ : J.IsRegular) (f : RealTest) :
    Edge.graph R f ≤ SymmetricGraph.graph (J.letterOp (magneticLetter σ f)).closure := by
  let A := J.letterOp (magneticLetter σ f)
  have hA : A.IsClosable := letterOp_closable hJ (magneticLetter σ f)
  have hc : IsClosed (SymmetricGraph.graph A.closure : Set (Double.Space (GNS.space R))) :=
    (show IsClosed (A.closure.graph : Set (GNS.space R × GNS.space R)) from
      hA.closure_isClosed).preimage
        (WithLp.prodContinuousLinearEquiv 2 ℂ (GNS.space R) (GNS.space R)).continuous
  intro z hz
  exact Edge.graph_induction R (P := fun w => w ∈ SymmetricGraph.graph A.closure)
    hc (hm.pair f) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun c _ => Submodule.smul_mem _ c) hz

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {O : Set (Point 2)} {f : RealTest}

/-- For every compact real test the two closed graphs coincide.
No core property of the common field domain is assumed. -/
theorem magnetic_graph (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    SymmetricGraph.graph (J.letterOp (magneticLetter σ f)).closure = Edge.graph R f := by
  refine le_antisymm ?_ (hm.graph_le hJ f)
  intro w hw
  refine RealTime.Chain.magnetic_essential h f hf w.fst w.snd fun v => ?_
  have he : ⟪w.snd, GNS.vector R v⟫_ℂ = ⟪w.fst, GNS.vector R (f :: v)⟫_ℂ :=
    hm.adjoint_pair hJ f v w hw
  rw [← inner_conj_symm, ← he, inner_conj_symm]

/-- Affiliation with the original magnetic algebra of the region. -/
theorem magnetic_original (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hf : Edge.Supported O f) :
    Original J (Edge.localAlg R O) (magneticLetter σ f) := by
  rw [Original, letterOp_eq, magnetic_graph h hJ hm hf.1]
  exact fun _ hB => Edge.graph_preserved R hB hf

theorem magnetic_affiliated (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hf : Edge.Supported O f) :
    IsAffiliated (J.letterOp (magneticLetter σ f)) (Edge.localAlg R O) :=
  (isAffiliated_iff_original hJ).mpr (magnetic_original h hJ hm hf)

/-- All letters of a local magnetic word are available on the given joint domain. -/
theorem magneticWord_slots (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) {v : List RealTest} (hv : FieldIdentity.LocalWord O v) :
    ∀ a ∈ magneticWord σ v, LocalSlot J (Edge.localAlg R O) a := by
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  exact (magnetic_original h hJ hm (f := g) (hv g hg)).localSlot hJ

end StressTensor.IsingIII.StarCore
