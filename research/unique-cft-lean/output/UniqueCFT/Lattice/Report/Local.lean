module

public import UniqueCFT.Lattice.Report.Bayes

/-! Locality of independent reports. Swapping a set of coordinates
between two independent copies preserves their joint law whenever the
single-letter laws coincide on that set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {I A : Type*}

/-- Dependence only on the letters at the indicated sites. -/
def Reads (S : Finset I) (f : (I → A) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

variable [DecidableEq I] {S T : Finset I} {f g : (I → A) → ℝ}

/-- Copy the entries in S from the first table and the rest from the second. -/
def splice (S : Finset I) (x y : I → A) : I → A :=
  fun i => if i ∈ S then x i else y i

def swap (S : Finset I) : ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) where
  toFun x := (splice S x.2 x.1, splice S x.1 x.2)
  invFun x := (splice S x.2 x.1, splice S x.1 x.2)
  left_inv := by
    intro x
    ext i <;> by_cases hi : i ∈ S <;> simp [splice, hi]
  right_inv := by
    intro x
    ext i <;> by_cases hi : i ∈ S <;> simp [splice, hi]

theorem Reads.splice (h : Reads S f) (x y : I → A) : f (Report.splice S x y) = f x :=
  h _ _ fun _ hi => ite_eq_left hi

theorem Reads.splice_of_disjoint (h : Reads T f) (hd : Disjoint S T) (x y : I → A) :
    f (Report.splice S x y) = f y :=
  h _ _ fun _ hi => ite_eq_right (Finset.disjoint_right.mp hd hi)

namespace Law

variable [Fintype I] [Fintype A] {p q : I → Law A}

theorem swap_mass (h : ∀ i ∈ S, p i = q i) (x : (I → A) × (I → A)) :
    ((array p).pair (array q)).mass (swap S x) = ((array p).pair (array q)).mass x := by
  simp only [pair, array, swap, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [splice, ite_eq_left hi, h i hi, mul_comm]
  · simp only [splice, ite_eq_right hi]

theorem swap_mean (h : ∀ i ∈ S, p i = q i) (F : (I → A) × (I → A) → ℝ) :
    ((array p).pair (array q)).mean F =
      ((array p).pair (array q)).mean (fun x => F (swap S x)) := by
  symm
  exact Fintype.sum_equiv (swap S) _ _ fun x => by rw [swap_mass h x]

theorem pair_left {B C : Type*} [Fintype B] [Fintype C] (p : Law B) (q : Law C)
    (f : B → ℝ) : (p.pair q).mean (fun x => f x.1) = p.mean f := by
  simpa only [mean_const, mul_one] using p.pair_factor q f (fun _ => 1)

theorem pair_right {B C : Type*} [Fintype B] [Fintype C] (p : Law B) (q : Law C)
    (g : C → ℝ) : (p.pair q).mean (fun x => g x.2) = q.mean g := by
  simpa only [mean_const, one_mul] using p.pair_factor q (fun _ => 1) g

/-- Changes in the report rules outside the test support are invisible. -/
theorem array_local (hf : Reads S f) (h : ∀ i ∈ S, p i = q i) :
    (array p).mean f = (array q).mean f := by
  rw [← pair_left (array p) (array q) f, swap_mean h]
  simpa only [swap, Equiv.coe_fn_mk, hf.splice] using pair_right (array p) (array q) f

/-- Two disjoint observations are independent for each hidden input. -/
theorem array_disjoint (hf : Reads S f) (hg : Reads T g) (hd : Disjoint S T) (p : I → Law A) :
    (array p).mean (fun x => f x * g x) = (array p).mean f * (array p).mean g := by
  rw [← pair_left (array p) (array p) (fun x => f x * g x),
    swap_mean (S := T) (p := p) (fun _ _ => rfl)]
  simpa only [swap, Equiv.coe_fn_mk, hf.splice_of_disjoint hd.symm, hg.splice] using
    (array p).pair_factor (array p) f g

end Law
end UniqueCFT.Report
end
