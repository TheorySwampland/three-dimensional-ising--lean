module

public import QFTInfra.WightmanAxiom.JointField
public import QFTModel.Ising3D.Definition
public import UniqueCFT.Conformal.Domain.WordTensor

/-! Matrix elements of two ordered products on a common invariant domain.
The adjoint reverses the first list, with the identical permutation on its
labels and conjugated tests. No Hilbert space completion is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Label : Type*} {J : JointField 2 H Label} {W : JointDistribution 2 Label}
    {n m : ℕ}

/-- Labels of the vacuum expectation of the adjoint word followed by the
second word, in the order of the conjugate tensor product. -/
def pairLabels (J : JointField 2 H Label) (l : Fin n → Label) (k : Fin m → Label) :
    Fin (n + m) → Label :=
  Fin.append (fun i => J.adjoint (l i.rev)) k

private theorem inner_star_append (hJ : J.IsRegular)
    (u v : List (JointField.Letter 2 Label)) :
    ⟪J.vector u, J.vector v⟫_ℂ = ⟪J.vacuum.val, J.vector (J.starWord u ++ v)⟫_ℂ := by
  induction u generalizing v with
  | nil =>
    simp only [JointField.vector, JointField.starWord, List.reverse_nil, List.map_nil,
      List.nil_append, JointField.word, List.prod_nil, one_apply_eq_self]
  | cons a u ih =>
    let b : JointField.Letter 2 Label := (J.adjoint a.1, JointField.conjugate a.2)
    have hs : J.starWord (a :: u) ++ v = J.starWord u ++ (b :: v) := by
      simp [JointField.starWord, b, List.append_assoc]
    rw [hs]
    refine Eq.trans ?_ (ih (b :: v))
    simp only [JointField.vector, JointField.word, List.map_cons, List.prod_cons,
      mul_apply_eq_comp]
    exact hJ.adjoint a.1 a.2 (J.word u J.vacuum) (J.word v J.vacuum)

private theorem conjugate_apply (f : SchwartzMap (Point 2) ℂ) (x : Point 2) :
    JointField.conjugate f x = conj (f x) := rfl

/-- The Gram entry for complex letters, including either empty word. -/
theorem word_gram (hJ : J.IsRegular) (hW : J.Represents W)
    (l : Fin n → Label) (k : Fin m → Label)
    (f : Fin n → SchwartzMap (Point 2) ℂ) (g : Fin m → SchwartzMap (Point 2) ℂ)
    (F : Test 2 n) (G : Test 2 m)
    (hF : ∀ x, F x = ∏ i, f i (x i)) (hG : ∀ x, G x = ∏ j, g j (x j)) :
    ⟪J.wordVector l f, J.wordVector k g⟫_ℂ =
      W (n + m) (pairLabels J l k) (F.conjTensorProduct G) := by
  let t := Fin.append (fun i : Fin n => JointField.conjugate (f i.rev)) g
  have ht (x : Config 2 (n + m)) : F.conjTensorProduct G x = ∏ i, t i (x i) := by
    rw [SchwartzMap.conjTensorProduct_apply, hF, hG, map_prod, Fin.prod_univ_add]
    simp only [t, Fin.append_left, Fin.append_right, conjugate_apply]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm]
    simp only [splitFirst, Fin.revPerm_apply, Fin.rev_rev]
  have hw : J.starWord (List.ofFn fun i => (l i, f i)) ++ List.ofFn (fun j => (k j, g j)) =
      List.ofFn (fun i => (pairLabels J l k i, t i)) := by
    rw [JointField.starWord, UniqueCFT.GNS.reverse_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    cases i using Fin.addCases <;>
      simp only [t, pairLabels, Fin.append_left, Fin.append_right, Function.comp_apply]
  rw [hW (n + m) (pairLabels J l k) t _ ht]
  unfold JointField.wordVector
  rw [inner_star_append hJ, hw]

private theorem complexify_apply (f : RealTest) (x : Point 2) :
    JointField.complexify f x = (f x : ℂ) := rfl

/-- The product presentation for real windows is taken before coercing
the resulting scalar to the complex numbers. -/
theorem real_word_gram (hJ : J.IsRegular) (hW : J.Represents W)
    (l : Fin n → Label) (k : Fin m → Label)
    (f : Fin n → RealTest) (g : Fin m → RealTest) (F : Test 2 n) (G : Test 2 m)
    (hF : ∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ))
    (hG : ∀ x, G x = ((∏ j, g j (x j) : ℝ) : ℂ)) :
    ⟪J.wordVector l (fun i => JointField.complexify (f i)),
     J.wordVector k (fun j => JointField.complexify (g j))⟫_ℂ =
      W (n + m) (pairLabels J l k) (F.conjTensorProduct G) := by
  refine word_gram hJ hW l k _ _ F G ?_ ?_
  · intro x
    simp only [hF x, Complex.ofReal_prod, complexify_apply]
  · intro x
    simp only [hG x, Complex.ofReal_prod, complexify_apply]

#check @pairLabels
#print axioms pairLabels
#check @word_gram
#print axioms word_gram
#check @real_word_gram
#print axioms real_word_gram

end StressTensor.IsingIII.OPE.Buffered.Tube
end
