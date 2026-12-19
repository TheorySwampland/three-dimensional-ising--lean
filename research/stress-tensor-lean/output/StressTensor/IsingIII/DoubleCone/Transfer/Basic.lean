module

public import StressTensor.IsingIII.DoubleCone.Closure

/-! A simultaneous change of the two types of tests on a local word
core. Composition and inversion use only the two open regions. -/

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

namespace Window

open scoped Classical

def relabel (e : Test O ≃ Test P) (f : RealTest) : RealTest :=
  if hf : Local O f then (e ⟨f,hf⟩).val else 0

variable {f : RealTest} {s : List RealTest} (e : Test O ≃ Test P)

theorem relabel_apply (hf : Local O f) : relabel e f = (e ⟨f,hf⟩).val := by
  rw [relabel, dite_eq_left hf]

theorem relabel_local (hf : Local O f) : Local P (relabel e f) := by
  rw [relabel_apply e hf]
  exact (e ⟨_,hf⟩).property

theorem relabel_word (hs : LocalWord O s) : LocalWord P (s.map (relabel e)) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact relabel_local e (hs f hf)

theorem relabel_inverse (hs : LocalWord P s) :
    (s.map (relabel e.symm)).map (relabel e) = s := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun f hf => ?_).trans (List.map_id s)
  dsimp only [Function.comp_apply, id]
  rw [relabel_apply e.symm (hs f hf), relabel_apply e (e.symm ⟨f,hs f hf⟩).property,
    Subtype.coe_eta, Equiv.apply_symm_apply]

theorem relabel_trans (d : Test P ≃ Test Q) (hs : LocalWord O s) :
    (s.map (relabel e)).map (relabel d) = s.map (relabel (e.trans d)) := by
  rw [List.map_map]
  refine List.map_congr_left fun f hf => ?_
  rw [Function.comp_apply, relabel_apply e (hs f hf), relabel_apply d (e ⟨f,hs f hf⟩).property,
    relabel_apply (e.trans d) (hs f hf)]
  rfl

end Window

/-- A common unitary, a bijection of each test space and both actions
on the original compact magnetic words. -/
structure Transfer (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (O P : Set (Point 2)) where
  U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R
  scalar : Window.Test O ≃ Window.Test P
  tensor : TensorTest O ≃ TensorTest P
  openSource : IsOpen O
  source : O.Nonempty
  openTarget : IsOpen P
  target : P.Nonempty
  words : ∀ s, LocalWord O s → U (GNS.vector R s) = GNS.vector R (s.map (Window.relabel scalar))
  stress : ∀ (A : TensorTest O) (s), LocalWord O s →
    U (D.tensorField M A.val (GNS.vector R s)) =
      D.tensorField M (tensor A).val (U (GNS.vector R s))

namespace Transfer

variable (S : Transfer D M O P)

theorem vacuum : S.U (GNS.vacuum R) = GNS.vacuum R := S.words [] (by simp [LocalWord])

theorem inverse_words (s : List RealTest) (hs : LocalWord P s) :
    S.U.symm (GNS.vector R s) = GNS.vector R (s.map (Window.relabel S.scalar.symm)) := by
  apply S.U.injective
  rw [S.U.apply_symm_apply, S.words _ (Window.relabel_word _ hs), Window.relabel_inverse _ hs]

def symm : Transfer D M P O where
  U := S.U.symm
  scalar := S.scalar.symm
  tensor := S.tensor.symm
  openSource := S.openTarget
  source := S.target
  openTarget := S.openSource
  target := S.source
  words := S.inverse_words
  stress := by
    intro B s hs
    apply S.U.injective
    rw [S.U.apply_symm_apply, S.inverse_words s hs,
      S.stress _ _ (Window.relabel_word _ hs), S.words _ (Window.relabel_word _ hs),
      Window.relabel_inverse _ hs, Equiv.apply_symm_apply]

def trans (T : Transfer D M P Q) : Transfer D M O Q where
  U := S.U.trans T.U
  scalar := S.scalar.trans T.scalar
  tensor := S.tensor.trans T.tensor
  openSource := S.openSource
  source := S.source
  openTarget := T.openTarget
  target := T.target
  words := by
    intro s hs
    rw [LinearIsometryEquiv.trans_apply, S.words _ hs, T.words _ (Window.relabel_word _ hs),
      Window.relabel_trans _ _ hs]
  stress := by
    intro A s hs
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, S.stress _ _ hs,
      S.words _ hs, T.stress _ _ (Window.relabel_word _ hs), Equiv.trans_apply]

end Transfer

#check @Window.relabel_apply
#print axioms Window.relabel_apply
#check @Window.relabel_word
#print axioms Window.relabel_word
#check @Window.relabel_inverse
#print axioms Window.relabel_inverse
#check @Window.relabel_trans
#print axioms Window.relabel_trans
#check @Transfer
#print axioms Transfer
#check @Transfer.vacuum
#print axioms Transfer.vacuum
#check @Transfer.inverse_words
#print axioms Transfer.inverse_words
#check @Transfer.symm
#print axioms Transfer.symm
#check @Transfer.trans
#print axioms Transfer.trans

end StressTensor.IsingIII.DoubleCone
end
