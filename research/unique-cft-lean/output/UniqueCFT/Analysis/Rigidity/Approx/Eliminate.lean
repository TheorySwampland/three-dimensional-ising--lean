module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Eliminate one integral coordinate after specialization. Degrees
are measured in the target, since the specialization of coefficients
may have a kernel. A single power of a lifted leading coefficient
clears all the divisions in a finite list. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} {x : S}

/-- A relation of least degree after discarding coefficients killed by the map. -/
structure Eliminant (φ : R →+* S) (x : S) where
  poly : R[X]
  survives : poly.map φ ≠ 0
  root : poly.eval₂ φ x = 0
  minimal : ∀ q : R[X], q.map φ ≠ 0 → q.eval₂ φ x = 0 →
    (poly.map φ).natDegree ≤ (q.map φ).natDegree

namespace Eliminant

theorem exists_of_relation (ha : ∃ q : R[X], q.map φ ≠ 0 ∧ q.eval₂ φ x = 0) :
    Nonempty (Eliminant φ x) := by
  classical
  have ht : ∃ n : ℕ, ∃ q : R[X], q.map φ ≠ 0 ∧ q.eval₂ φ x = 0 ∧
      (q.map φ).natDegree = n := by
    obtain ⟨q,hq,he⟩ := ha
    exact ⟨_,q,hq,he,rfl⟩
  obtain ⟨p,hp,he,hd⟩ := Nat.find_spec ht
  exact ⟨⟨p,hp,he,fun q hq hr => hd.trans_le (Nat.find_min' ht ⟨q,hq,hr,rfl⟩)⟩⟩

variable (E : Eliminant φ x)

def lead : R := E.poly.coeff (E.poly.map φ).natDegree

theorem lead_map : φ E.lead = (E.poly.map φ).leadingCoeff := by
  rw [lead,← coeff_map,coeff_natDegree]

theorem lead_ne : φ E.lead ≠ 0 := E.lead_map.trans_ne (leadingCoeff_ne_zero.mpr E.survives)

theorem positive : (E.poly.map φ).natDegree ≠ 0 := by
  intro hz
  have ht := E.root
  rw [eval₂_eq_eval_map,eq_C_of_natDegree_eq_zero hz,eval_C] at ht
  exact E.survives ((eq_C_of_natDegree_eq_zero hz).trans (by rw [ht,map_zero]))

variable [IsDomain S]

theorem derivative_ne [CharZero S] : E.poly.derivative.eval₂ φ x ≠ 0 := by
  intro hh
  have hn : E.poly.derivative.map φ ≠ 0 := by
    rw [← derivative_map]
    exact Polynomial.derivative_ne_zero.mpr E.positive
  have hd := E.minimal _ hn hh
  rw [← derivative_map] at hd
  exact (natDegree_derivative_lt E.positive).not_ge hd

private theorem drop {P Q : S[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hd : P.natDegree ≤ Q.natDegree) :
    (C P.leadingCoeff * Q - C Q.leadingCoeff * (P * X^(Q.natDegree-P.natDegree))).degree <
      Q.degree := by
  have ha := leadingCoeff_ne_zero.mpr hp
  have hb := leadingCoeff_ne_zero.mpr hq
  have he : (C P.leadingCoeff * Q).degree =
      (C Q.leadingCoeff * (P * X^(Q.natDegree-P.natDegree))).degree := by
    rw [degree_C_mul ha,degree_C_mul hb,degree_mul_X_pow,degree_eq_natDegree hp,
      degree_eq_natDegree hq,← Nat.cast_add,Nat.add_sub_of_le hd]
  have hl : (C P.leadingCoeff * Q).leadingCoeff =
      (C Q.leadingCoeff * (P * X^(Q.natDegree-P.natDegree))).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
      leadingCoeff_mul_X_pow,mul_comm]
  exact (degree_sub_lt_left he (mul_ne_zero (C_ne_zero.mpr ha) hq) hl).trans_eq (degree_C_mul ha)

theorem divide (n : ℕ) (q : R[X]) (hq : q.eval₂ φ x = 0)
    (hd : (q.map φ).natDegree ≤ n) :
    ∃ u : R[X], (C (E.lead ^ n) * q - E.poly * u).map φ = 0 := by
  induction n generalizing q with
  | zero =>
    have hz : q.map φ = 0 := by
      by_contra hn
      exact E.positive (Nat.eq_zero_of_le_zero ((E.minimal q hn hq).trans hd))
    exact ⟨0,by simp [hz]⟩
  | succ n ih =>
    by_cases hz : q.map φ = 0
    · exact ⟨0,by simp [Polynomial.map_mul,hz]⟩
    let b := q.coeff (q.map φ).natDegree
    let k := (q.map φ).natDegree - (E.poly.map φ).natDegree
    let r := C E.lead * q - C b * (E.poly * X^k)
    have hr : r.eval₂ φ x = 0 := by simp only [r,eval₂_sub,eval₂_mul,hq,E.root,mul_zero,zero_mul,sub_zero]
    have hd' : (r.map φ).natDegree ≤ n := by
      by_cases h0 : r.map φ = 0
      · simp [h0]
      apply Nat.le_of_lt_succ
      refine lt_of_lt_of_le (natDegree_lt_natDegree h0 ?_) hd
      have hb : φ b = (q.map φ).leadingCoeff := by unfold b; rw [← coeff_map,coeff_natDegree]
      simp only [r,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
        E.lead_map,hb]
      exact drop E.survives hz (E.minimal q hz hq)
    obtain ⟨u,hu⟩ := ih r hr hd'
    refine ⟨u + C (E.lead ^ n) * C b * X^k,?_⟩
    have he : C (E.lead ^ (n+1)) * q - E.poly * (u + C (E.lead ^ n) * C b * X^k) =
        C (E.lead ^ n) * r - E.poly*u := by
      rw [pow_succ,map_mul]
      unfold r
      ring
    rw [he]
    exact hu

theorem clear {ι : Type*} [Finite ι] (f : ι → R[X]) (hf : ∀ i, (f i).eval₂ φ x = 0) :
    ∃ (s : R) (u r : ι → R[X]), φ s ≠ 0 ∧ (∀ i, C s * f i = E.poly * u i + r i) ∧
      ∀ i j, φ ((r i).coeff j) = 0 := by
  classical
  let := Fintype.ofFinite ι
  let n := Finset.univ.sup (fun i => ((f i).map φ).natDegree)
  have h (i : ι) := E.divide n (f i) (hf i) (Finset.le_sup
    (f := fun j => ((f j).map φ).natDegree) (Finset.mem_univ i))
  choose u hu using h
  refine ⟨E.lead^n,u,fun i => C (E.lead^n) * f i - E.poly*u i,?_,?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ E.lead_ne
  · intro i
    exact (add_sub_cancel _ _).symm
  intro i j
  rw [← coeff_map,hu i,coeff_zero]

end Eliminant

variable [IsDomain S] [CharZero S]

theorem eliminate (φ : R →+* S) (x : S)
    (ha : ∃ q : R[X], q.map φ ≠ 0 ∧ q.eval₂ φ x = 0)
    {ι : Type*} [Finite ι] (f : ι → R[X]) (hf : ∀ i, (f i).eval₂ φ x = 0) :
    ∃ (p : R[X]) (s : R) (u r : ι → R[X]), p.eval₂ φ x = 0 ∧
      p.derivative.eval₂ φ x ≠ 0 ∧ φ s ≠ 0 ∧ (∀ i, C s * f i = p * u i + r i) ∧
      ∀ i j, φ ((r i).coeff j) = 0 := by
  obtain ⟨E⟩ := Eliminant.exists_of_relation ha
  obtain ⟨s,u,r,hs,he,hr⟩ := E.clear f hf
  exact ⟨E.poly,s,u,r,E.root,E.derivative_ne,hs,he,hr⟩

end UniqueCFT.Rigidity.Approx
end
