module

public import QFTInfra.WightmanAxiom.ScalarField
public import OSReconstruction.Wightman.Reconstruction.Core

/-! Real Schwartz words and their Wightman inner products. Reversing
the first word is the Borchers involution on real tests. The order of
all spacetime variables is kept explicitly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

/-- Real spacetime tests as Hermitian letters. -/
abbrev Letter (d : ℕ) := SchwartzMap (Point d) ℝ

variable {d n : ℕ}

def tensor (u : List (Letter d)) : Test d u.length :=
  SchwartzMap.productTensor fun i => SchwartzMap.postcompCLM Complex.ofRealCLM (u.get i)

theorem tensor_apply (u : List (Letter d)) (x : Config d u.length) :
    tensor u x = ∏ i, (u.get i (x i) : ℂ) := by
  rw [tensor, SchwartzMap.productTensor_apply]
  rfl

/-- One component of a finite Borchers sequence. -/
def borchers (u : List (Letter d)) : BorchersSequence d :=
  .single u.length (tensor u)

/-- The actual Wightman distribution applied to the product of a word. -/
def moment (W : NPointFamily d) (u : List (Letter d)) : ℂ :=
  W u.length (tensor u)

theorem moment_ofFn (W : NPointFamily d) (f : Fin n → Letter d) (h : Test d n)
    (hh : ∀ x, h x = ∏ i, (f i (x i) : ℂ)) :
    moment W (List.ofFn f) = W n h := by
  refine W_eq_of_cast W _ n List.length_ofFn _ h fun x => ?_
  rw [tensor_apply, hh, ← Equiv.prod_comp (finCongr (List.length_ofFn (f := f)))]
  simp only [List.get_ofFn, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]

private theorem get_reverse_left (u v : List (Letter d))
    (h : (u.reverse ++ v).length = u.length + v.length) (i : Fin u.length) :
    (u.reverse ++ v).get (Fin.cast h.symm (Fin.castAdd v.length i)) = u.get i.rev := by
  simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd]
  rw [List.getElem_append_left (by simpa only [List.length_reverse] using i.isLt),
    List.getElem_reverse]
  congr 1
  simp [Fin.val_rev]
  omega

private theorem get_reverse_right (u v : List (Letter d))
    (h : (u.reverse ++ v).length = u.length + v.length) (j : Fin v.length) :
    (u.reverse ++ v).get (Fin.cast h.symm (Fin.natAdd u.length j)) = v.get j := by
  simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd]
  rw [List.getElem_append_right (by simp)]
  simp

/-- A single tensor pair has exactly the moment of the reflected
left word followed by the unchanged right word. -/
theorem moment_reverse_append (W : NPointFamily d) (u v : List (Letter d)) :
    moment W (u.reverse ++ v) =
      W (u.length + v.length) ((tensor u).conjTensorProduct (tensor v)) := by
  have h : (u.reverse ++ v).length = u.length + v.length := by simp
  refine W_eq_of_cast W _ _ h _ _ fun x => ?_
  rw [tensor_apply, ← Equiv.prod_comp (finCongr h.symm), Fin.prod_univ_add,
    SchwartzMap.conjTensorProduct_apply, tensor_apply, tensor_apply, map_prod]
  simp only [finCongr_apply, get_reverse_left u v h, get_reverse_right u v h, Complex.conj_ofReal]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  simp only [splitFirst, Fin.revPerm_apply, Fin.rev_rev]

variable [NeZero d]

theorem borchers_inner (R : WightmanFamily d) (u v : List (Letter d)) :
    WightmanInnerProduct d R.W (borchers u) (borchers v) = moment R.W (u.reverse ++ v) := by
  rw [borchers, borchers, WightmanInnerProduct_single_single d R.W R.axioms.linear,
    moment_reverse_append]

theorem hermitian (R : WightmanFamily d) (u v : List (Letter d)) :
    conj (moment R.W (v.reverse ++ u)) = moment R.W (u.reverse ++ v) := by
  rw [← borchers_inner, ← borchers_inner]
  exact (WightmanInnerProduct_hermitian_of R.W R.axioms.hermitian _ _).symm

end UniqueCFT.GNS
end
