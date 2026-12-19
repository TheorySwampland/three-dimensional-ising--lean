module

public import StressTensor.IsingIII.StarCore.Magnetic.Main
public import QFTInfra.WightmanAxiom.LocalAlgebra

/-! Identification of the scalar subsystem. Its definition closes only
the pure real vacuum words. The equality with the original magnetic net
is independent of the choice of the joint domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Label : Type*} {R : WightmanFamily 2} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)}
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {σ : Label} {v : List RealTest}

/-- A fixed scalar component determines at most one algebra on a region. -/
theorem scalarAlgebra_unique {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {F : JointField d E Label}
    {P : Set (Point d)} {M N : VonNeumannAlgebra E}
    (hM : F.IsScalarAlgebra σ P M) (hN : F.IsScalarAlgebra σ P N) : M = N :=
  VonNeumannAlgebra.ext fun B => (hM B).trans (hN B).symm

theorem magnetic_iff_scalar : Magnetic J σ ↔ J.adjoint σ = σ ∧
    ∀ v : List RealTest, J.scalarVector σ v = GNS.vector R v := Iff.rfl

theorem Magnetic.scalarVector (hm : Magnetic J σ) (v : List RealTest) :
    J.scalarVector σ v = GNS.vector R v := hm.2 v

/-- The graph equality holds even for noncompact real windows. -/
theorem Magnetic.scalarGraph (hm : Magnetic J σ) (f : RealTest) :
    J.scalarGraph σ f = Edge.graph R f := by
  simp only [JointField.scalarGraph, hm.scalarVector]
  rfl

/-- The original magnetic net realizes the scalar subsystem on every set. -/
theorem Magnetic.scalarAlgebra (hm : Magnetic J σ) (O : Set (Point 2)) :
    J.IsScalarAlgebra σ O (Edge.localAlg R O) := by
  intro B
  rw [Edge.mem_localAlg]
  constructor
  · intro hh A hA hg
    refine hh A ⟨hA, fun f hf z hz => ?_⟩
    have ht := hg f hf.1 hf.2
    rw [hm.scalarGraph] at ht
    exact ht z hz
  · intro hh A hA
    refine hh A hA.1 fun f hc hs => ?_
    rw [hm.scalarGraph]
    exact hA.2 f ⟨hc,hs⟩

theorem Magnetic.algebra_iff (hm : Magnetic J σ) {M : VonNeumannAlgebra (GNS.space R)} :
    J.IsScalarAlgebra σ O M ↔ M = Edge.localAlg R O :=
  ⟨fun hM => scalarAlgebra_unique hM (hm.scalarAlgebra O), fun he => he.symm ▸ hm.scalarAlgebra O⟩

/-- For a compact real smearing, closure on the whole joint domain gives
the very same graph as closure on the magnetic words alone. -/
theorem magnetic_closure_scalarGraph (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    SymmetricGraph.graph (J.letterOp (magneticLetter σ f)).closure = J.scalarGraph σ f :=
  (magnetic_graph h hJ hm hf).trans (hm.scalarGraph f).symm

end StressTensor.IsingIII.StarCore
end
