module

public import UniqueCFT.Analysis.Rigidity.Curve.IndexAdd
import Mathlib.Tactic.Ring

/-! At a common root of equal multiplicity the two changes of sign
cancel. At every other root exactly one of the two fractions has a
pole, and that pole accounts for the whole jump. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {p q : ℝ[X]} {x : ℝ}

theorem left_mul_self (hp : p ≠ 0) (x : ℝ) : signLeft x (p*p) = 1 := by
  rw [signLeft,mul_comp,signRight_mul_self (comp_reflect_ne hp)]

theorem equal_jump (hp : p ≠ 0) (hq : q ≠ 0)
    (he : p.rootMultiplicity x = q.rootMultiplicity x) : jump (p*q) x = 0 := by
  obtain ⟨u,hu,hx⟩ := extract_root x hp
  obtain ⟨v,hv,hy⟩ := extract_root x hq
  let r := (X-C x)^p.rootMultiplicity x
  have hr : r ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [←he] at hv
  have h₁ : p*q = r*r*(u*v) := (congrArg₂ (· * ·) hu hv).trans (mul_mul_mul_comm r u r v)
  have h₂ : (u*v).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hx hy
  rw [h₁,jump,signRight_mul,left_mul,signRight_mul_self hr,left_mul_self hr,
    signRight_of_eval_ne_zero h₂,left_nonroot h₂,sub_self]

theorem charge_swap (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    charge p q x + charge q p x = jump (p*q) x := by
  rcases lt_trichotomy (p.rootMultiplicity x) (q.rootMultiplicity x) with h|h|h
  · have hn : ¬pole p q x := fun e => h.not_ge e.2.le
    rw [charge,charge,ite_eq_right hn,ite_eq_left (show pole q p x from ⟨hp,h⟩),zero_add,
      mul_comm q]
  · have h₁ : ¬pole p q x := fun e => h.not_gt e.2
    have h₂ : ¬pole q p x := fun e => h.not_lt e.2
    rw [charge,charge,ite_eq_right h₁,ite_eq_right h₂,equal_jump hp hq h,zero_add]
  have hn : ¬pole q p x := fun e => h.not_ge e.2.le
  rw [charge,charge,ite_eq_right hn,ite_eq_left (show pole p q x from ⟨hq,h⟩),add_zero]

theorem index_product (hp : p ≠ 0) (hq : q ≠ 0) :
    index p q = ∑ x ∈ (p*q).roots.toFinset, charge p q x := by
  rw [index,roots_mul (mul_ne_zero hp hq),Multiset.toFinset_add]
  apply Finset.sum_subset Finset.subset_union_left
  intro x _ hx
  have hn : ¬pole p q x := fun h => hx (Multiset.mem_toFinset.mpr
    (mem_roots'.mpr (rootMultiplicity_pos'.mp ((Nat.zero_le _).trans_lt h.2))))
  exact ite_eq_right hn

theorem index_swap_with (hj : ∀ f : ℝ[X], (∑ x ∈ f.roots.toFinset, jump f x) =
    (1-(-1:ℝ)^f.natDegree)*(sign f.leadingCoeff:ℝ)) (p q : ℝ[X]) :
    index p q + index q p =
      (1-(-1:ℝ)^(p.natDegree+q.natDegree))*(sign p.leadingCoeff:ℝ)*(sign q.leadingCoeff:ℝ) := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp [index_zero,zero_index]
  rcases eq_or_ne q 0 with rfl|hq
  · simp [index_zero,zero_index]
  rw [index_product hp hq,index_product hq hp,mul_comm q p,← Finset.sum_add_distrib]
  simp_rw [charge_swap hp hq]
  rw [hj,natDegree_mul hp hq,leadingCoeff_mul,sign_mul,coe_mul,mul_assoc]

end UniqueCFT.Rigidity.Curve
end
