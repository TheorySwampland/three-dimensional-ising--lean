module

public import StressTensor.IsingIII.DoubleCone.Transfer.Basic

/-! The compact magnetic word core identifies the full graphs. The
same maps also intertwine the local algebras and any magnetic parity. -/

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

variable {O P Q : Set (Point 2)} {D : Source hσ p ha} {M : RealTime.Unit.Model μ R p}

namespace Transfer

variable (S : Transfer D M O P)

theorem transport {G H : Submodule ℂ (GNS.space R × GNS.space R)}
    {Y Z : List RealTest → GNS.space R}
    (hc : G = (Submodule.span ℂ {p | ∃ v, LocalWord O v ∧
      p = (GNS.vector R v, Y v)}).topologicalClosure)
    (hw : H = (Submodule.span ℂ {p | ∃ v, LocalWord P v ∧
      p = (GNS.vector R v, Z v)}).topologicalClosure)
    (he : ∀ v, LocalWord O v → S.U (Y v) = Z (v.map (Window.relabel S.scalar))) :
    Graph.Transport S.U G H :=
  Graph.of_push (P := LocalWord O) (Q := LocalWord P)
    (X := fun v => GNS.vector R v) (X' := fun v => GNS.vector R v) (Y := Y) (Y' := Z)
    S.U (List.map (Window.relabel S.scalar)) hc hw (fun _ hv => Window.relabel_word _ hv)
    (fun _ hu => ⟨_, Window.relabel_word S.scalar.symm hu, Window.relabel_inverse S.scalar hu⟩)
    S.words he

theorem magnetic_graph (f : Window.Test O) :
    Graph.Transport S.U (Magnetic.graph R f.val) (Magnetic.graph R (S.scalar f).val) := by
  refine S.transport (Y := fun v => GNS.vector R (f.val :: v))
    (Z := fun v => GNS.vector R ((S.scalar f).val :: v))
    (magnetic_core hσ S.openSource S.source f.val f.property)
    (magnetic_core hσ S.openTarget S.target _ (S.scalar f).property) ?_
  intro v hv
  have hw : LocalWord O (f.val :: v) := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact f.property
    exact hv k hk
  rw [S.words _ hw, List.map_cons, Window.relabel_apply S.scalar f.property]

theorem tensor_graph (A : TensorTest O) :
    Graph.Transport S.U (D.tensorOp M A.val).closure.graph
      (D.tensorOp M (S.tensor A).val).closure.graph := by
  refine S.transport (Y := fun v => D.tensorField M A.val (GNS.vector R v))
    (Z := fun v => D.tensorField M (S.tensor A).val (GNS.vector R v))
    (tensor_word_graph D M A.val S.openSource S.source)
    (tensor_word_graph D M (S.tensor A).val S.openTarget S.target) ?_
  intro s hs
  rw [S.stress _ _ hs, S.words _ hs]

theorem algebra : conjugate S.U (Edge.localAlg R O) = Edge.localAlg R P := by
  apply Magnetic.localAlg
  · intro f hf
    exact ⟨_, (S.scalar ⟨f,hf⟩).property, S.magnetic_graph ⟨f,hf⟩⟩
  · intro g hg
    have ht := S.magnetic_graph (S.scalar.symm ⟨g,hg⟩)
    rw [Equiv.apply_symm_apply] at ht
    exact ⟨_, (S.scalar.symm ⟨g,hg⟩).property, ht⟩

theorem parity (Γ : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hΓ : ∀ v, Γ (GNS.vector R v) = (-1 : ℂ) ^ v.length • GNS.vector R v)
    (x : GNS.space R) : S.U (Γ x) = Γ (S.U x) := by
  have he : (Γ.trans S.U).toContinuousLinearEquiv.toContinuousLinearMap =
      (S.U.trans Γ).toContinuousLinearEquiv.toContinuousLinearMap := by
    have hd := polynomial_dense hσ.2.1.reconstruction S.openSource S.source
    unfold polynomial at hd
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨v,hv,rfl⟩
    change S.U (Γ (GNS.vector R v)) = Γ (S.U (GNS.vector R v))
    rw [hΓ, map_smul, S.words v hv, hΓ, List.length_map]
  exact DFunLike.congr_fun he x

end Transfer

#check @Transfer.transport
#print axioms Transfer.transport
#check @Transfer.magnetic_graph
#print axioms Transfer.magnetic_graph
#check @Transfer.tensor_graph
#print axioms Transfer.tensor_graph
#check @Transfer.algebra
#print axioms Transfer.algebra
#check @Transfer.parity
#print axioms Transfer.parity

end StressTensor.IsingIII.DoubleCone
end
