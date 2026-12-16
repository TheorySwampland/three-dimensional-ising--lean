module

public import UniqueCFT.Field.GNS.Wightman

/-! Vacuum words cut at one insertion. Every extension of the algebraic
field gives the same left and right vectors, and changing the insertion
recovers the specified joint Wightman distribution exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {X : Type*} {n : ℕ}

/-- Prefix on the adjoint side of the inner product. -/
def leftWord (f : Fin n → X) (i : Fin (n+1)) := ((List.ofFn f).take i.val).reverse

/-- Suffix on the vector side of the inner product. -/
def rightWord (f : Fin n → X) (i : Fin (n+1)) := (List.ofFn f).drop i.val

@[simp] theorem leftWord_zero (f : Fin n → X) : leftWord f 0 = [] := by simp [leftWord]

@[simp] theorem rightWord_last (f : Fin n → X) : rightWord f (Fin.last n) = [] := by
  exact List.drop_eq_nil_of_le (by simp)

theorem leftWord_succ (f : Fin n → X) (i : Fin n) :
    leftWord f i.succ = f i :: leftWord f i.castSucc := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp only [leftWord, Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem hi,
    List.getElem_ofFn, List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem rightWord_castSucc (f : Fin n → X) (i : Fin n) :
    rightWord f i.castSucc = f i :: rightWord f i.succ := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp only [rightWord, Fin.val_succ, Fin.val_castSucc, List.drop_eq_getElem_cons hi,
    List.getElem_ofFn]

theorem cut_update (f : Fin n → X) (i : Fin n) (a : X) :
    (leftWord f i.castSucc).reverse ++ a :: rightWord f i.succ =
      List.ofFn (Function.update f i a) := by
  have hi : i.val < (List.ofFn f).length := by simp
  have he : (List.ofFn f).set i.val a = List.ofFn (Function.update f i a) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
    by_cases hij : i.val = j
    · subst j
      simp
    · rw [ite_eq_right hij, Function.update_of_ne]
      exact fun h => hij (congrArg Fin.val h.symm)
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi] at he
  simpa only [leftWord, List.reverse_reverse, Fin.val_castSucc, rightWord, Fin.val_succ] using he

variable {d : ℕ} [NeZero d] {R : WightmanFamily d}

/-- Action on the cyclic word vectors, independent of values beyond
the algebraic domain. -/
def Acts (R : WightmanFamily d) (A : Letter d → space R → space R) : Prop :=
  ∀ f u, A f (vector R u) = vector R (f :: u)

theorem acts_of_extends {A : Letter d → space R → space R} (h : (family R).Extends A) :
    Acts R A := fun f u => Family.Extends.vector _ h f u

theorem algebraic_acts (R : WightmanFamily d) : Acts R (family R).algebraicField :=
  acts_of_extends (family R).algebraicField_extends

theorem Acts.insertion {A : Letter d → space R → space R} (ha : Acts R A)
    (f : Fin n → Letter d) (i : Fin n) (a : Letter d) (h : Test d n)
    (hh : ∀ x, h x = ∏ j, ((Function.update f i a) j (x j) : ℂ)) :
    ⟪vector R (leftWord f i.castSucc), A a (vector R (rightWord f i.succ))⟫_ℂ = R.W n h := by
  rw [ha a, inner_vector, cut_update]
  exact moment_ofFn R.W _ h hh

end UniqueCFT.GNS
end
