module

public import QFTInfra.WightmanAxiom.JointField
public import StressTensor.IsingIII.RealTime.Schur.Vacuum
public import StressTensor.IsingIII.StarCore.Word.Main

/-! The smeared operators are the actions of the given joint field on its
actual common domain. A local slot records both actions in a single pair
of Hilbert graph relations for one fixed von Neumann algebra. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : JointField 2 E Label)

/-- The partial operator obtained by forgetting only the target domain. -/
def letterOp (a : JointField.Letter 2 Label) : E →ₗ.[ℂ] E :=
  ⟨J.domain, J.domain.subtype.comp (J.act a.1 a.2)⟩

theorem letterOp_apply (a : JointField.Letter 2 Label) (ξ : J.domain) :
    letterOp J a ξ = (J.act a.1 a.2 ξ).val := rfl

theorem letterOp_formal (hJ : J.IsRegular) (a : JointField.Letter 2 Label) :
    (letterOp J a).IsFormalAdjoint
      (letterOp J (J.adjoint a.1, JointField.conjugate a.2)) :=
  fun ξ η => hJ.adjoint a.1 a.2 ξ η

variable [CompleteSpace E] (M : VonNeumannAlgebra E)

/-- Affiliation of the closure of the given common-domain field. -/
def Original (a : JointField.Letter 2 Label) : Prop :=
  SymmetricGraph.Affiliated (SymmetricGraph.graph (letterOp J a).closure) M

/-- One affiliated relation suffices for both the letter and its formal
adjoint on the domain. This permits non-self-adjoint field components. -/
def LocalSlot (a : JointField.Letter 2 Label) : Prop :=
  ∃ G : Submodule ℂ (Double.Space E), SymmetricGraph.Affiliated G M ∧
    (∀ ξ : J.domain, Double.pair ξ.val (J.act a.1 a.2 ξ).val ∈ G) ∧
    ∀ ξ : J.domain, Double.pair ξ.val (J.act (J.adjoint a.1) (JointField.conjugate a.2) ξ).val
      ∈ adjointGraph G

end StressTensor.IsingIII.StarCore
end
