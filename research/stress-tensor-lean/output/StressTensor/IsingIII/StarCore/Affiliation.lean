module

public import StressTensor.IsingIII.StarCore.Field.Main
public import QFTInfra.WightmanAxiom.Affiliation

/-! Connect the original joint-field operators to the doubled Hilbert
graph. The adjoint action is required only on the common field domain.
A word may contain a field or its conjugate component at each slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped ComplexConjugate

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label}

theorem letterOp_eq (J : JointField 2 E Label) (a : JointField.Letter 2 Label) :
    letterOp J a = J.letterOp a := rfl

theorem conjugate_tsupport (f : SchwartzMap (Point 2) ℂ) :
    tsupport ⇑(JointField.conjugate f) = tsupport ⇑f := by
  unfold tsupport
  congr 1
  ext x
  change conj (f x) ≠ 0 ↔ f x ≠ 0
  simp

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

/-- The ordinary product graph and the Hilbert direct sum express the
same affiliation condition for the closure of a closable operator. -/
theorem isAffiliated_iff_graph {A : E →ₗ.[ℂ] E} (hc : A.IsClosable) :
    IsAffiliated A M ↔ SymmetricGraph.Affiliated (SymmetricGraph.graph A.closure) M := by
  constructor
  · intro h B hB v hv
    exact h.2 B hB v.ofLp hv
  · intro h
    refine ⟨hc, ?_⟩
    rintro B hB ⟨x, y⟩ hxy
    exact h B hB (Double.pair x y) hxy

theorem isAffiliated_iff_original (hJ : J.IsRegular) {a : JointField.Letter 2 Label} :
    IsAffiliated (J.letterOp a) M ↔ Original J M a :=
  isAffiliated_iff_graph (letterOp_closable hJ a)

theorem localSlot_of_affiliated (hJ : J.IsRegular) {a : JointField.Letter 2 Label}
    (ha : IsAffiliated (J.letterOp a) M) : LocalSlot J M a :=
  ((isAffiliated_iff_original hJ).mp ha).localSlot hJ

/-- A factor and its formal adjoint can be treated from a single
affiliation hypothesis, including in words with mixed orientations. -/
theorem localSlot_of_either (hJ : J.IsRegular) {a : JointField.Letter 2 Label}
    (ha : IsAffiliated (J.letterOp a) M ∨
      IsAffiliated (J.letterOp (J.adjoint a.1, JointField.conjugate a.2)) M) :
    LocalSlot J M a := by
  rcases ha with ha | ha
  · exact localSlot_of_affiliated hJ ha
  have he := (localSlot_of_affiliated hJ ha).adjoint hJ
  simpa only [hJ.involutive a.1, conjugate_twice, Prod.mk.eta] using he

theorem localSlots_of_word (hJ : J.IsRegular) {O : Set (Point 2)}
    {w : List (JointField.Letter 2 Label)} (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, J.AffiliatedOn a.1 O M ∨ J.AffiliatedOn (J.adjoint a.1) O M) :
    ∀ a ∈ w, LocalSlot J M a := by
  intro a h
  obtain ⟨hc, hs⟩ := hw a h
  apply localSlot_of_either hJ
  rcases ha a h with h₁ | h₂
  · exact Or.inl (h₁ _ hc hs)
  exact Or.inr (h₂ _ (by rw [HasCompactSupport, conjugate_tsupport]; exact hc)
    (by rw [conjugate_tsupport]; exact hs))

end StressTensor.IsingIII.StarCore
end
