module

public import StressTensor.IsingIII.StarCore.Field.Adjoint

/-! Simultaneous graph realization of an ordered field word and its
adjoint word. The list of graphs works for all vectors in the common
domain, including the vacuum. -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : JointField 2 E Label)

private theorem word_cons_apply (a : JointField.Letter 2 Label)
    (w : List (JointField.Letter 2 Label)) (ξ : J.domain) :
    J.word (a :: w) ξ = J.act a.1 a.2 (J.word w ξ) := by
  rw [JointField.word, List.map_cons, List.prod_cons, mul_apply_eq_comp]
  rfl

private theorem word_star_cons_apply (a : JointField.Letter 2 Label)
    (w : List (JointField.Letter 2 Label)) (ξ : J.domain) :
    J.word (J.starWord (a :: w)) ξ =
      J.word (J.starWord w) (J.act (J.adjoint a.1) (JointField.conjugate a.2) ξ) := by
  simp only [JointField.starWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    JointField.word, List.prod_append, List.prod_singleton, mul_apply_eq_comp]

variable [CompleteSpace E] (M : VonNeumannAlgebra E)

/-- One graph list realizes both words on the entire common domain.
The last field acts first in the original word and last in the adjoint. -/
theorem domain_word (w : List (JointField.Letter 2 Label)) (h : ∀ a ∈ w, LocalSlot J M a) :
    ∃ u : List (Submodule ℂ (Double.Space E)), (∀ G ∈ u, SymmetricGraph.Affiliated G M) ∧
      ∀ ξ : J.domain, Acts u ξ.val (J.word w ξ).val ∧
        ActsStar u ξ.val (J.word (J.starWord w) ξ).val := by
  induction w with
  | nil =>
    refine ⟨[], fun _ hG => (List.not_mem_nil hG).elim, fun ξ => ?_⟩
    exact ⟨acts_nil.mpr rfl, actsStar_nil.mpr rfl⟩
  | cons a w ih =>
    obtain ⟨G, hG, hg, hs⟩ := h a List.mem_cons_self
    obtain ⟨u, hu, hw⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨G :: u, ?_, fun ξ => ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL
      · exact hG
      · exact hu L hL
    rw [word_cons_apply, word_star_cons_apply]
    exact ⟨acts_cons.mpr ⟨_, (hw ξ).1, hg (J.word w ξ)⟩,
      actsStar_cons.mpr ⟨_, hs ξ, (hw (J.act (J.adjoint a.1) (JointField.conjugate a.2) ξ)).2⟩⟩

/-- Vacuum specialization with the joint field's own star operation. -/
theorem local_word (w : List (JointField.Letter 2 Label)) (h : ∀ a ∈ w, LocalSlot J M a) :
    ∃ u : List (Submodule ℂ (Double.Space E)), (∀ G ∈ u, SymmetricGraph.Affiliated G M) ∧
      Acts u J.vacuum.val (J.vector w) ∧ ActsStar u J.vacuum.val (J.vector (J.starWord w)) := by
  obtain ⟨u, hu, hw⟩ := domain_word J M w h
  exact ⟨u, hu, hw J.vacuum⟩

/-- A bounded commutant operator may be tested against the two actual
words with independent inputs from the common domain. -/
theorem domain_word_commutant (w : List (JointField.Letter 2 Label))
    (h : ∀ a ∈ w, LocalSlot J M a) (ξ η : J.domain) {B : E →L[ℂ] E} (hB : B ∈ M.commutant) :
    ⟪B η.val, (J.word w ξ).val⟫_ℂ = ⟪(J.word (J.starWord w) η).val, (star B) ξ.val⟫_ℂ := by
  obtain ⟨u, hu, hw⟩ := domain_word J M w h
  exact (hw ξ).1.commutant_pair (hw η).2 hu hB

end StressTensor.IsingIII.StarCore
