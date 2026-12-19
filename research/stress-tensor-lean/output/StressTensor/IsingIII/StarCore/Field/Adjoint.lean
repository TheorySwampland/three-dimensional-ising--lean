module

public import StressTensor.IsingIII.StarCore.Field.Basic

/-! A densely defined formal adjoint makes each original letter closable.
The adjoint relation of its affiliated closure then supplies the conjugate
letter, with no second affiliation assumption. -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label} {a : JointField.Letter 2 Label}

theorem letterOp_mem (J : JointField 2 E Label) (a : JointField.Letter 2 Label)
    (ξ : J.domain) :
    Double.pair ξ.val (J.act a.1 a.2 ξ).val ∈ SymmetricGraph.graph (letterOp J a).closure :=
  LinearPMap.le_graph_of_le (letterOp J a).le_closure ((letterOp J a).mem_graph ξ)

theorem conjugate_twice (f : SchwartzMap (QFTInfra.Foundation.Point 2) ℂ) :
    JointField.conjugate (JointField.conjugate f) = f :=
  SchwartzMap.ext fun x => Complex.conj_conj (f x)

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

/-- The Hilbert adjoint of the conjugate letter is a closed extension. -/
theorem letterOp_closable (hJ : J.IsRegular) (a : JointField.Letter 2 Label) :
    (letterOp J a).IsClosable := by
  have hd : Dense ((letterOp J (J.adjoint a.1, JointField.conjugate a.2)).domain : Set E) :=
    hJ.dense
  exact LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨_, LinearPMap.adjoint_isClosed hd, (letterOp_formal J hJ a).symm.le_adjoint hd⟩

/-- Extend the common-domain pairing by continuity in the graph variable. -/
theorem letterOp_mem_adjoint (hJ : J.IsRegular) (a : JointField.Letter 2 Label)
    (ξ : J.domain) :
    Double.pair ξ.val (J.act (J.adjoint a.1) (JointField.conjugate a.2) ξ).val ∈
      adjointGraph (SymmetricGraph.graph (letterOp J a).closure) := by
  apply pair_mem_adjointGraph.mpr
  intro x y hxy
  change (x, y) ∈ (letterOp J a).closure.graph at hxy
  rw [← (letterOp_closable hJ a).graph_closure_eq_closure_graph] at hxy
  have hc : IsClosed {z : E × E | ⟪z.2, ξ.val⟫_ℂ =
      ⟪z.1, (J.act (J.adjoint a.1) (JointField.conjugate a.2) ξ).val⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  refine hc.closure_subset_iff.mpr ?_ hxy
  intro z hz
  obtain ⟨η, rfl⟩ := (letterOp J a).mem_graph_iff'.mp hz
  exact hJ.adjoint a.1 a.2 η ξ

/-- An affiliated field closure realizes both graph actions on the common domain. -/
theorem Original.localSlot (ha : Original J M a) (hJ : J.IsRegular) : LocalSlot J M a :=
  ⟨SymmetricGraph.graph (letterOp J a).closure, ha, letterOp_mem J a, letterOp_mem_adjoint hJ a⟩

/-- Interchanging the roles of the two letters uses the same pair of relations. -/
theorem LocalSlot.adjoint (ha : LocalSlot J M a) (hJ : J.IsRegular) :
    LocalSlot J M (J.adjoint a.1, JointField.conjugate a.2) := by
  obtain ⟨G, hG, h, hstar⟩ := ha
  refine ⟨adjointGraph G, adjointGraph_affiliated hG, hstar, fun ξ => ?_⟩
  change Double.pair ξ.val
    (J.act (J.adjoint (J.adjoint a.1)) (JointField.conjugate (JointField.conjugate a.2)) ξ).val
    ∈ adjointGraph (adjointGraph G)
  rw [hJ.involutive a.1, conjugate_twice]
  exact le_adjointGraph_adjointGraph G (h ξ)

/-- Affiliation of the original closure suffices also for the adjoint slot. -/
theorem Original.localSlot_adjoint (ha : Original J M a) (hJ : J.IsRegular) :
    LocalSlot J M (J.adjoint a.1, JointField.conjugate a.2) :=
  (ha.localSlot hJ).adjoint hJ

end StressTensor.IsingIII.StarCore
