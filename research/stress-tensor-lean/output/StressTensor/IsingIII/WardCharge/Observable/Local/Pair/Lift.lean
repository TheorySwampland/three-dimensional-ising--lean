module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Vector
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Insert a correlated test at one letter and its adjacent stress slot.
The first coordinate belongs to the original field in either order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Pair

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped SchwartzMap InnerProductSpace

variable {m n : ℕ}

/-- Read the marked coordinate and then the stress coordinate. -/
def pairEquiv : Config 2 2 ≃L[ℝ] Current.Pair :=
  ContinuousLinearEquiv.finTwoArrow ℝ (Point 2)

def encode : Current.PairTest →L[ℂ] Test 2 2 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pairEquiv

def decode : Test 2 2 →L[ℂ] Current.PairTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pairEquiv.symm

theorem encode_apply (G : Current.PairTest) (z : Config 2 2) :
    encode G z = G (z 0, z 1) := rfl

theorem decode_apply (G : Test 2 2) (z : Current.Pair) :
    decode G z = G ![z.1,z.2] := rfl

theorem decode_encode (G : Current.PairTest) : decode (encode G) = G := by
  apply SchwartzMap.ext
  intro z
  change G (pairEquiv (pairEquiv.symm z)) = G z
  rw [ContinuousLinearEquiv.apply_symm_apply]

def order (j : Fin (m+2)) (i : Fin (m+1)) : Fin (m+2) → Fin (m+2) :=
  Fin.addCases (motive := fun _ => Fin (m+2))
    (fun a : Fin m => j.succAbove (i.succAbove a)) ![j.succAbove i, j]

theorem order_surjective (j : Fin (m+2)) (i : Fin (m+1)) :
    Function.Surjective (order j i) := by
  intro a
  cases a using Fin.succAboveCases j with
  | x => exact ⟨Fin.natAdd m (1 : Fin 2), by rw [order, Fin.addCases_right]; rfl⟩
  | p a =>
    cases a using Fin.succAboveCases i with
    | x => exact ⟨Fin.natAdd m (0 : Fin 2), by rw [order, Fin.addCases_right]; rfl⟩
    | p a => exact ⟨a.castAdd 2, by rw [order, Fin.addCases_left]⟩

/-- Spectators come first, followed by the original and the inserted field. -/
def gather (j : Fin (m+2)) (i : Fin (m+1)) :
    Config 2 (m+2) ≃L[ℝ] Config 2 (m+2) :=
  (LinearEquiv.funCongrLeft ℝ (Point 2)
    (Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (order_surjective j i)))).toContinuousLinearEquiv

theorem gather_apply (j : Fin (m+2)) (i : Fin (m+1)) (z : Config 2 (m+2)) :
    gather j i z = Fin.append (fun a : Fin m => z (j.succAbove (i.succAbove a)))
      ![z (j.succAbove i), z j] := by
  funext a
  change z (order j i a) = _
  cases a using Fin.addCases with
  | left a => rw [order, Fin.addCases_left, Fin.append_left]
  | right a =>
    rw [order, Fin.addCases_right, Fin.append_right]
    fin_cases a <;> rfl

def attach (F : Test 2 m) : Test 2 2 →L[ℂ] Test 2 (m+2) where
  toFun G := F.tensorProduct G
  map_add' := SchwartzMap.tensorProduct_add_right F
  map_smul' := SchwartzMap.tensorProduct_smul_right F
  cont := SchwartzMap.tensorProduct_continuous_right F

/-- Insert a joint test in the two orders. The value of f at i is ignored. -/
def lift (b : Bool) : {n : ℕ} → Fin n → (Fin n → Current.Test) →
    Current.PairTest →L[ℂ] Test 2 (n+1)
  | 0, i, _ => Fin.elim0 i
  | _m+1, i, f =>
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (gather (slot b i) i)).comp
      ((attach (SchwartzMap.productTensor (f ∘ i.succAbove))).comp encode)

private theorem prod_except (g : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    (∏ a, g (i.succAbove a)) = ∏ a ∈ Finset.univ.erase i, g a := by
  have he := (Fin.prod_univ_succAbove (Function.update g i 1) i).symm.trans
    (Finset.prod_erase_mul Finset.univ (Function.update g i 1) (Finset.mem_univ i)).symm
  simp only [Function.update_self, one_mul, mul_one,
    Function.update_of_ne (Fin.succAbove_ne _ _)] at he
  exact he.trans (Finset.prod_congr rfl fun a ha =>
    Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _)

theorem lift_apply (b : Bool) (i : Fin n) (f : Fin n → Current.Test)
    (G : Current.PairTest) (z : Config 2 (n+1)) :
    lift b i f G z =
      (∏ a ∈ Finset.univ.erase i, f a (z ((slot b i).succAbove a))) *
        G (z ((slot b i).succAbove i), z (slot b i)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    change (SchwartzMap.productTensor (f ∘ i.succAbove)).tensorProduct
      (encode G) (gather (slot b i) i z) = _
    rw [gather_apply, SchwartzMap.tensorProduct_fin_append_apply, encode_apply,
      SchwartzMap.productTensor_apply]
    exact congrArg (· * G (z ((slot b i).succAbove i), z (slot b i)))
      (prod_except (fun a => f a (z ((slot b i).succAbove a))) i)

theorem lift_relative (b : Bool) (i : Fin n) (f : Fin n → Current.Test)
    (h : Current.Time) (η : Current.Space) :
    lift b i f (Current.relative (f i) h η) =
      splitTest (slot b i) i (SchwartzMap.productTensor f) (Current.window h η) := by
  apply SchwartzMap.ext
  intro z
  rw [lift_apply, Current.relative_apply, splitTest_apply, SchwartzMap.productTensor_apply]
  simp only [Function.comp_apply]
  rw [← mul_assoc, Finset.prod_erase_mul Finset.univ
    (fun a => f a (z ((slot b i).succAbove a))) (Finset.mem_univ i)]

theorem lift_product (b : Bool) (i : Fin n) (f : Fin n → Current.Test)
    (p q : Current.Test) :
    lift b i f (SCV.schwartzExternalProduct p q) =
      SchwartzMap.productTensor ((slot b i).insertNth q (Function.update f i p)) := by
  apply SchwartzMap.ext
  intro z
  rw [lift_apply, SCV.schwartzExternalProduct_apply, SchwartzMap.productTensor_apply,
    Fin.prod_univ_succAbove _ (slot b i)]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  let g := fun a => Function.update f i p a (z ((slot b i).succAbove a))
  have he : (∏ a, g a) =
      (∏ a ∈ Finset.univ.erase i, f a (z ((slot b i).succAbove a))) *
        p (z ((slot b i).succAbove i)) := by
    rw [← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a ha => ?_) ?_
    · unfold g
      rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
    · unfold g
      rw [Function.update_self]
  rw [he, mul_comm (q _), mul_assoc]

end StressTensor.IsingIII.WardCharge.Observable.Local.Pair
end
