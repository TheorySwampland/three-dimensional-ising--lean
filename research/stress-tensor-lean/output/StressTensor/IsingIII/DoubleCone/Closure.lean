module

public import StressTensor.IsingIII.DoubleCone.LocalWord.Main
public import StressTensor.IsingIII.DoubleCone.MatrixTest.Main
public import StressTensor.IsingIII.FieldIdentity.LocalGraph

/-! Closure on compact magnetic words in the original physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

/-- Real magnetic words are a core in every open, nonempty region of the
same GNS realization. No stress is involved in this assertion. -/
theorem magnetic_core (hσ : IsMagneticCFTLimit ν z μ R Δ) {O : Set (Point 2)}
    (ho : IsOpen O) (hn : O.Nonempty) : MagneticCore R O := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact fun f _ => magnetic_local_graph hσ (a := a) ⟨ha, ht⟩ (RealTime.Unit.model hσ p) f ho hn

theorem ActsOnWords.original_graph (hv : ActsOnWords Δ V) (hσ : IsMagneticCFTLimit ν z μ R Δ)
    {f : RealTest} (hf : Window.Local cone f) :
    Graph.Transport V (Magnetic.graph R f) (Magnetic.graph R (magneticPush Δ f)) :=
  hv.graph (magnetic_core hσ isOpen_cone ⟨0, zero_mem_cone⟩)
    (magnetic_core hσ isOpen_wedge wedge_nonempty) hf

theorem ActsOnWords.original_algebra (hv : ActsOnWords Δ V) (hσ : IsMagneticCFTLimit ν z μ R Δ) :
    conjugate V (Edge.localAlg R cone) = Edge.localAlg R wedge :=
  hv.localAlg (magnetic_core hσ isOpen_cone ⟨0, zero_mem_cone⟩)
    (magnetic_core hσ isOpen_wedge wedge_nonempty)

variable (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

/-- The one-insertion identity on magnetic words. The same V acts on
the input and on the output, and the stress test has all nine components. -/
def ActsOnStress (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) : Prop :=
  ∀ (A : TensorTest cone) (v : List RealTest), LocalWord cone v →
    V (D.tensorField M A.val (GNS.vector R v)) =
      D.tensorField M (tensorEquiv A).val (GNS.vector R (v.map (magneticPush Δ)))

theorem stress_graph (hv : ActsOnWords Δ V) (ht : ActsOnStress D M V) (A : TensorTest cone) :
    Graph.Transport V (D.tensorOp M A.val).closure.graph
      (D.tensorOp M (tensorEquiv A).val).closure.graph :=
  hv.transport (Y := fun v => D.tensorField M A.val (GNS.vector R v))
    (Z := fun v => D.tensorField M (tensorEquiv A).val (GNS.vector R v))
    (tensor_word_graph D M A.val isOpen_cone ⟨0, zero_mem_cone⟩)
    (tensor_word_graph D M (tensorEquiv A).val isOpen_wedge wedge_nonempty) (ht A)

/-- The two domains are carried onto one another. -/
theorem stress_domain (hv : ActsOnWords Δ V) (ht : ActsOnStress D M V) (A : TensorTest cone)
    (ξ : GNS.space R) :
    ξ ∈ (D.tensorOp M A.val).closure.domain ↔
      V ξ ∈ (D.tensorOp M (tensorEquiv A).val).closure.domain :=
  (stress_graph D M hv ht A).domain_iff ξ

theorem stress_intertwine (hv : ActsOnWords Δ V) (ht : ActsOnStress D M V) (A : TensorTest cone)
    (ξ : (D.tensorOp M A.val).closure.domain) :
    (D.tensorOp M (tensorEquiv A).val).closure
      ⟨V ξ.val, (stress_domain D M hv ht A ξ.val).mp ξ.property⟩ =
        V ((D.tensorOp M A.val).closure ξ) :=
  (stress_graph D M hv ht A).intertwine ξ

#check @magnetic_core
#print axioms magnetic_core
#check @ActsOnWords.original_graph
#print axioms ActsOnWords.original_graph
#check @ActsOnWords.original_algebra
#print axioms ActsOnWords.original_algebra
#check @ActsOnStress
#print axioms ActsOnStress
#check @stress_graph
#print axioms stress_graph
#check @stress_domain
#print axioms stress_domain
#check @stress_intertwine
#print axioms stress_intertwine

end StressTensor.IsingIII.DoubleCone
end
