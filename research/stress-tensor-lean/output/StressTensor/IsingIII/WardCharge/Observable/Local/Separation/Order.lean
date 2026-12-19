module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Tensor
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Moving an additional field past exactly one letter of an ordered
word. No commutation with any other letter is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Separation

open Filter Set Metric QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology SchwartzMap InnerProductSpace

variable {n : ℕ}

private theorem insert_prod {M : Type*} [Monoid M] (b : M)
    (i : Fin n) (a : Fin n → M) (h : b * a i = a i * b) :
    (List.ofFn (i.castSucc.insertNth b a : Fin (n+1) → M)).prod =
      (List.ofFn (i.succ.insertNth b a : Fin (n+1) → M)).prod := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hs : ∀ k : Fin (n+1),
        (k.succ.insertNth b a : Fin (n+2) → M) =
          Fin.cons (a 0) (k.insertNth b (Fin.tail a)) := by
      intro k
      exact (congrArg (fun q : Fin (n+1) → M => (k.succ.insertNth b q : Fin (n+2) → M))
        (Fin.cons_self_tail a).symm).trans (Fin.insertNth_succ_cons k b _ _)
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.insertNth_zero', hs, Fin.insertNth_zero',
        List.ofFn_cons, List.ofFn_cons, List.ofFn_cons, List.prod_cons, List.prod_cons,
        List.prod_cons, List.ofFn_succ, List.prod_cons]
      rw [← mul_assoc, h, mul_assoc]
      rfl
    | succ i =>
      rw [Fin.castSucc_succ, hs, hs, List.ofFn_cons, List.ofFn_cons,
        List.prod_cons, List.prod_cons, ih i (Fin.tail a) h]

private theorem combine_insert {α β γ : Type*} (F : α → β → γ)
    (j : Fin (n+1)) (a : α) (l : Fin n → α) (b : β) (f : Fin n → β) :
    (fun k => F ((j.insertNth a l : Fin (n+1) → α) k) ((j.insertNth b f : Fin (n+1) → β) k)) =
      (j.insertNth (F a b) (fun i => F (l i) (f i)) : Fin (n+1) → γ) := by
  funext k
  cases k using Fin.succAboveCases j <;> simp

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label} {W : JointDistribution 2 Label}

/-- Adjacent commutation for a product test in a joint distribution. -/
theorem adjacent (hJ : J.IsLocal) (hw : J.Represents W)
    (i : Fin n) (b : Label) (l : Fin n → Label)
    (g : 𝓢(Point 2, ℂ)) (f : Fin n → 𝓢(Point 2, ℂ))
    (hs : ∀ x ∈ tsupport ⇑g, ∀ y ∈ tsupport ⇑(f i), Minkowski.Spacelike (x - y)) :
    W (n+1) (i.castSucc.insertNth b l)
      (SchwartzMap.productTensor (i.castSucc.insertNth g f)) =
    W (n+1) (i.succ.insertNth b l)
      (SchwartzMap.productTensor (i.succ.insertNth g f)) := by
  have hcomm : J.act b g * J.act (l i) (f i) = J.act (l i) (f i) * J.act b g :=
    LinearMap.ext (fun ξ => hJ b (l i) g (f i) hs ξ)
  have he (j : Fin (n+1)) :
      W (n+1) (j.insertNth b l) (SchwartzMap.productTensor (j.insertNth g f)) =
        ⟪J.vacuum.val, ((List.ofFn (j.insertNth (J.act b g)
          (fun k => J.act (l k) (f k)) : Fin (n+1) → Module.End ℂ J.domain)).prod J.vacuum).val⟫_ℂ := by
    rw [hw _ _ _ _ (SchwartzMap.productTensor_apply _)]
    simp only [JointField.wordVector, JointField.vector, JointField.word, List.map_ofFn,
      Function.comp_def, combine_insert (fun a u => J.act a u)]
  rw [he,he,insert_prod (J.act b g) i (fun k => J.act (l k) (f k)) hcomm]

end StressTensor.IsingIII.WardCharge.Observable.Local.Separation
end
