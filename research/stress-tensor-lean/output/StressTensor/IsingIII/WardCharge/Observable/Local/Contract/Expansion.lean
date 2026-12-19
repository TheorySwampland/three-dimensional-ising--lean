module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Pair.Joint
public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Translate
public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Generator
import Mathlib.Tactic.Ring

/-! Expand the absolute Ward velocity in the relative coordinate of a
marked insertion. The identity holds on Schwartz tests before applying
the vector-valued distribution, separately in both orders. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open StressTensor.IsingIII.OPE.Buffered.Tube
open StressTensor.IsingIII.RealTime.Tube (realPoint)
open scoped InnerProductSpace

variable {n : ℕ}

theorem realBasis_translate (k : Fin 10) (x y : Point 2) (j : Fin 3) :
    realBasis k y j =
      ∑ r, Polynomial.coeff k r (realPoint x) * realBasis r (y - x) j := by
  have h : realPoint x + realPoint (y - x) = realPoint y := by
    funext a
    simp [realPoint]
  have he := Polynomial.basis_add k (realPoint x) (realPoint (y - x)) j
  simpa only [h, Polynomial.basis_real, realBasis] using he

/-- A coefficient at the marked point acts only on that test. -/
theorem weighted_realTensor (i : Fin n) (f : Fin n → RealTest) (k r : Fin 10)
    (x : Config 2 n) :
    realTensor (Function.update f i (Polynomial.weighted k r (f i))) x =
      Polynomial.coeff k r (realPoint (x i)) * realTensor f x := by
  let g := Function.update f i (Polynomial.weighted k r (f i))
  have he : (∏ a ∈ Finset.univ.erase i, (g a (x a) : ℂ)) =
      ∏ a ∈ Finset.univ.erase i, (f a (x a) : ℂ) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [show g a = f a from Function.update_of_ne (Finset.mem_erase.mp ha).1 _ _]
  rw [realTensor_apply, realTensor_apply,
    ← Finset.prod_erase_mul Finset.univ (fun a => (g a (x a) : ℂ)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun a => (f a (x a) : ℂ)) (Finset.mem_univ i),
    he, show g i = Polynomial.weighted k r (f i) from Function.update_self _ _ _,
    Polynomial.weighted_complex, mul_left_comm]

/-- On either branch the translated test is exactly the joint two-slot
test, with the unmarked letters in their original order. -/
theorem lift_expansion (b : Bool) (i : Fin n) (f : Fin n → RealTest)
    (h : Current.Time) (η : Current.Space) (k : Fin 10) (j : Fin 3) :
    Pair.lift b i (fun a => JointField.complexify (f a))
      (Pair.weight (realBasis k) j (Current.relative (JointField.complexify (f i)) h η)) =
      ∑ r, splitTest (slot b i) i
        (realTensor (Function.update f i (Polynomial.weighted k r (f i))))
        (Insertion.window h η r j) := by
  refine SchwartzMap.ext fun z => ?_
  rw [Pair.lift_weight_apply (realBasis_temperate k),
    Pair.lift_relative b i (fun a => JointField.complexify (f a)), splitTest_apply, sum_apply]
  let x := z ∘ (slot b i).succAbove
  let y := z (slot b i)
  change realBasis k y j * (realTensor f x * Current.window h η (y - x i)) = _
  rw [realBasis_translate k (x i) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [splitTest_apply, weighted_realTensor, Insertion.window, weight_apply (realBasis_temperate r)]
  simp only [x, y, Function.comp_apply]
  ring

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Y : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hY : Y.IsRegular) (hw : Y.Represents W) (τ : JointField.TensorLabel 2 Λ)
    (ξ : H) (l : Fin n → Λ) (i : Fin n) (f : Fin n → RealTest)
    (h : Current.Time) (η : Current.Space) (k : Fin 10)

theorem branch_eq_lift (j : Fin 3) (b : Bool) :
    (∑ r, Insertion.branch hY hw τ l i h η r j b
      (realTensor (Function.update f i (Polynomial.weighted k r (f i))))) =
      distribution hY hw ((slot b i).insertNth (τ 0 j) l)
        (Pair.lift b i (fun a => JointField.complexify (f a))
          (Pair.weight (realBasis k) j (Current.relative (JointField.complexify (f i)) h η))) := by
  rw [lift_expansion, map_sum]
  simp only [Insertion.branch, relativeVector_apply]

/-- Pairing the tested insertion with an arbitrary vector gives the joint
commutator, in the order stress before field minus stress after field. -/
theorem tested_eq_joint :
    ⟪ξ, Insertion.tested hY hw τ l i h η k f⟫_ℂ =
      Complex.I * Pair.joint hY hw τ ξ l i (fun a => JointField.complexify (f a))
        (realBasis k) 0 (Current.relative (JointField.complexify (f i)) h η) := by
  rw [Insertion.tested, inner_smul_right, inner_sum, Pair.joint_apply]
  refine congrArg (Complex.I * ·) (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, branch_eq_lift, branch_eq_lift]

#check @realBasis_translate
#print axioms realBasis_translate
#check @weighted_realTensor
#print axioms weighted_realTensor
#check @lift_expansion
#print axioms lift_expansion
#check @branch_eq_lift
#print axioms branch_eq_lift
#check @tested_eq_joint
#print axioms tested_eq_joint

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
