module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Basic
public import QFTInfra.WightmanAxiom.JointField
public import QFTModel.Ising3D.Definition
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Real magnetic words and arbitrary joint words on the same domain.
Both adjoint reversal and the derivation rule are finite identities. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology InnerProductSpace ComplexConjugate

variable {E Label : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E Label}

/-- The ordered list operator and its reversed star word form an
adjoint pair on the common domain, including the empty product. -/
theorem word_paired (h : J.IsRegular) (w : List (JointField.Letter 2 Label)) :
    Paired (J.word w) (J.word (J.starWord w)) := by
  induction w with
  | nil => intro x y; simp [JointField.word, JointField.starWord]
  | cons a w ih =>
    have ha : Paired (J.act a.1 a.2) (J.act (J.adjoint a.1) (JointField.conjugate a.2)) :=
      Paired.symm (fun x y => (h.adjoint a.1 a.2 x y).symm)
    simpa only [JointField.word, JointField.starWord, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      using ha.mul ih

theorem word_append (J : JointField 2 E Label) (u w : List (JointField.Letter 2 Label)) :
    J.word (u ++ w) = J.word u * J.word w := by
  rw [JointField.word, List.map_append, List.prod_append]
  rfl

/-- Magnetic test windows give a list in the joint alphabet. -/
def magneticList (σ : Label) (v : List RealTest) : List (JointField.Letter 2 Label) :=
  v.map fun f => (σ, JointField.complexify f)

theorem star_magneticList {σ : Label} (hσ : J.adjoint σ = σ) (v : List RealTest) :
    J.starWord (magneticList σ v) = magneticList σ v.reverse := by
  have he (f : RealTest) :
      JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    ext x
    exact Complex.conj_ofReal (f x)
  simp only [magneticList, JointField.starWord, ← List.map_reverse, List.map_map,
    Function.comp_def, hσ, he]

theorem magnetic_paired {σ : Label} (h : J.IsRegular) (hσ : J.adjoint σ = σ)
    (v : List RealTest) : Paired (J.word (magneticList σ v)) (J.word (magneticList σ v.reverse)) :=
  (star_magneticList hσ v) ▸ word_paired h (magneticList σ v)

private theorem prod_step {D : Submodule ℂ E} {n : ℕ} (a : Fin (n+1) → Module.End ℂ D) :
    (List.ofFn a).prod = a 0 * (List.ofFn (Fin.tail a)).prod := by
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- The same local charge can act in each slot of a word. -/
theorem variation_prod {D : Submodule ℂ E} (Q : Module.End ℂ D)
    {n : ℕ} (a : Fin n → Module.End ℂ D) :
    variation Q (List.ofFn a).prod =
      ∑ i, (List.ofFn (Function.update a i (variation Q (a i)))).prod := by
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    rw [prod_step, variation_mul, ih, Fin.sum_univ_succ, prod_step, Function.update_self,
      Fin.tail_update_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_step, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
    rfl

end StressTensor.IsingIII.WardCharge.Observable.Local
end
