module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Joint
public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Merge two adjacent operators into a single slot of the original
word. The other operators retain their order on the common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped SchwartzMap InnerProductSpace

variable {m n : ℕ}

section Ordered

variable {M : Type*} [Monoid M]

private theorem step (A : Fin (n+1) → M) :
    (List.ofFn A).prod = A 0 * (List.ofFn (Fin.tail A)).prod := by
  rw [List.ofFn_succ, List.prod_cons]
  rfl

private theorem factors (i : Fin n) (A : Fin n → M) :
    ∃ L R : M, ∀ B, (List.ofFn (Function.update A i B)).prod = L * B * R := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨1, (List.ofFn (Fin.tail A)).prod, fun B => ?_⟩
      rw [step, Function.update_self, Fin.tail_update_zero, one_mul]
    | succ i =>
      obtain ⟨L,R,h⟩ := ih i (Fin.tail A)
      refine ⟨A 0 * L, R, fun B => ?_⟩
      rw [step, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ, h]
      simp only [mul_assoc]

theorem insert_prod (b : Bool) (i : Fin n) (A : Fin n → M) (B : M) :
    (List.ofFn ((slot b i).insertNth B A : Fin (n+1) → M)).prod =
      (List.ofFn (Function.update A i (if b then A i * B else B * A i))).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hs (k : Fin (n+1)) :
        (k.succ.insertNth B A : Fin (n+2) → M) =
          Fin.cons (A 0) (k.insertNth B (Fin.tail A)) :=
      (congrArg (fun v : Fin (n+1) → M => (k.succ.insertNth B v : Fin (n+2) → M))
        (Fin.cons_self_tail A).symm).trans (Fin.insertNth_succ_cons k B _ _)
    cases i using Fin.cases with
    | zero =>
      rw [step (Function.update _ _ _), Function.update_self, Fin.tail_update_zero]
      cases b with
      | false =>
        rw [show slot false (0 : Fin (n+1)) = 0 from rfl, Fin.insertNth_zero',
          List.ofFn_cons, List.prod_cons, step A]
        exact (mul_assoc B (A 0) _).symm
      | true =>
        rw [show slot true (0 : Fin (n+1)) = (0 : Fin (n+1)).succ from rfl, hs,
          Fin.insertNth_zero', List.ofFn_cons, List.ofFn_cons, List.prod_cons, List.prod_cons]
        exact (mul_assoc (A 0) B _).symm
    | succ i =>
      rw [show slot b i.succ = (slot b i).succ by cases b <;> rfl, hs,
        List.ofFn_cons, List.prod_cons, ih i (Fin.tail A), step (Function.update A _ _),
        Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
      rfl

end Ordered

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pairing after replacing the marked slot is linear in the replacement.
No continuity in unbounded operators is needed. -/
def probe (Y : JointField 2 H Λ) (ξ : H) (i : Fin n) (A : Fin n → Module.End ℂ Y.domain) :
    Module.End ℂ Y.domain →ₗ[ℂ] ℂ where
  toFun B := ⟪ξ, ((List.ofFn (Function.update A i B)).prod Y.vacuum).val⟫_ℂ
  map_add' B C := by
    obtain ⟨L,R,h⟩ := factors i A
    rw [h, h, h, mul_add, add_mul, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
  map_smul' c B := by
    obtain ⟨L,R,h⟩ := factors i A
    rw [h, h, mul_smul_comm, smul_mul_assoc, LinearMap.smul_apply,
      Submodule.coe_smul, inner_smul_right]
    rfl

theorem probe_apply (Y : JointField 2 H Λ) (ξ : H) (i : Fin n)
    (A : Fin n → Module.End ℂ Y.domain) (B : Module.End ℂ Y.domain) :
    probe Y ξ i A B =
      ⟪ξ, ((List.ofFn (Function.update A i B)).prod Y.vacuum).val⟫_ℂ := rfl

variable [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hW : Y.Represents W) (τ : JointField.TensorLabel 2 Λ)
    (ξ : H) (l : Fin n → Λ) (i : Fin n) (f : Fin n → Current.Test)
    (X : Point 2 → Fin 3 → ℂ)

theorem branch_word (b : Bool) (a : Λ) (p q : Current.Test) :
    branch hY hW ξ l i f b a (SCV.schwartzExternalProduct p q) =
      probe Y ξ i (fun s => Y.act (l s) (f s))
        (if b then Y.act (l i) p * Y.act a q else Y.act a q * Y.act (l i) p) := by
  let A := fun s => Y.act (l s) (f s)
  have he :
      (fun t => Y.act (((slot b i).insertNth a l : Fin (n+1) → Λ) t)
        (((slot b i).insertNth q (Function.update f i p) : Fin (n+1) → Current.Test) t)) =
      ((slot b i).insertNth (Y.act a q) (Function.update A i (Y.act (l i) p)) :
        Fin (n+1) → Module.End ℂ Y.domain) := by
    funext t
    cases t using Fin.succAboveCases (slot b i) with
    | x => simp only [Fin.insertNth_apply_same]
    | p s =>
      simp only [Fin.insertNth_apply_succAbove]
      by_cases hs : s = i
      · subst s; simp only [Function.update_self]
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]
  rw [branch_product, JointField.wordVector, JointField.vector, JointField.word,
    List.map_ofFn, Function.comp_def, he, insert_prod, Function.update_self,
    Function.update_idem]
  rfl

/-- The current against a product test is the commutator of the contracted
operator with the marked field, inserted between the original spectators. -/
theorem joint_product (hX : Contract.Temperate X) (k : Fin 3) (p q : Current.Test) :
    joint hY hW τ ξ l i f X k (SCV.schwartzExternalProduct p q) =
      let Q := Contract.current (fun a j => Y.act (τ a j)) X k q
      probe Y ξ i (fun s => Y.act (l s) (f s)) (Q * Y.act (l i) p - Y.act (l i) p * Q) := by
  dsimp only
  rw [joint_eq_sum, Contract.current_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_product hX, branch_word, branch_word, map_sub]
  rfl

theorem fixed_variation (hX : Contract.Temperate X) (h : Current.Time) (η : Current.Space) :
    Complex.I * joint hY hW τ ξ l i f X 0 (Current.fixed (f i) h η) =
      let A := fun s => Y.act (l s) (f s)
      let Q := Contract.current (fun a j => Y.act (τ a j)) X 0 (Current.window h η)
      ⟪ξ, ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val⟫_ℂ := by
  rw [Current.fixed, joint_product hY hW τ ξ l i f X hX]
  dsimp only
  rw [← smul_eq_mul, ← map_smul]
  rfl

end StressTensor.IsingIII.WardCharge.Observable.Local.Pair
end
