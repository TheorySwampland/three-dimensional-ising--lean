module

public import UniqueCFT.Analysis.Rigidity.Approx.Preparation
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Finite coordinates for a polynomial of bounded degree and for a
monic polynomial of prescribed degree. Both descriptions commute
with any change of coefficient ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open Polynomial
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

def row (u : Fin n → R) : R[X] := ∑ j, monomial j.val (u j)

theorem row_coeff (u : Fin n → R) (i : ℕ) :
    (row u).coeff i = if h : i < n then u ⟨i,h⟩ else 0 := by
  rw [row,finsetSum_coeff]
  by_cases h : i < n
  · rw [dite_eq_left h,Finset.sum_eq_single_of_mem (⟨i,h⟩ : Fin n) (Finset.mem_univ _)]
    · exact coeff_monomial_same i _
    intro j _ hj
    exact coeff_monomial_of_ne _ (fun he => hj (Fin.ext he.symm))
  rw [dite_eq_right h]
  exact Finset.sum_eq_zero fun j _ => coeff_monomial_of_ne _ (fun he => h (he ▸ j.isLt))

theorem row_degree (u : Fin n → R) : (row u).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [row_coeff,dite_eq_right hi.not_gt]

theorem row_map (φ : R →+* S) (u : Fin n → R) :
    (row u).map φ = row (fun j => φ (u j)) := by
  ext i
  rw [coeff_map,row_coeff,row_coeff]
  split <;> simp

theorem row_recover {p : R[X]} (hp : p.degree < n) :
    row (fun j : Fin n => p.coeff j.val) = p := by
  ext i
  rw [row_coeff]
  split
  · rfl
  exact ((degree_lt_iff_coeff_zero _ _).mp hp i (by omega)).symm

def principal (u : Fin n → R) : R[X] := X^n + row u

theorem principal_monic (u : Fin n → R) : (principal u).Monic :=
  monic_X_pow_add (row_degree u)

theorem principal_degree [Nontrivial R] (u : Fin n → R) : (principal u).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [principal,degree_add_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact row_degree u

theorem principal_coeff (u : Fin n → R) {i : ℕ} (hi : i < n) :
    (principal u).coeff i = u ⟨i,hi⟩ := by
  rw [principal,coeff_add,coeff_X_pow,ite_eq_right hi.ne,zero_add,row_coeff,dite_eq_left hi]

theorem principal_map (φ : R →+* S) (u : Fin n → R) :
    (principal u).map φ = principal (fun j => φ (u j)) := by
  rw [principal,principal,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,row_map]

theorem principal_recover {p : R[X]} (hp : p.Monic) (hn : p.natDegree = n) :
    principal (fun j : Fin n => p.coeff j.val) = p := by
  ext i
  rcases lt_trichotomy i n with h|rfl|h
  · exact principal_coeff _ h
  · rw [principal,coeff_add,coeff_X_pow_self,coeff_eq_zero_of_degree_lt (row_degree _),add_zero]
    rw [← hn,hp.coeff_natDegree]
  rw [principal,coeff_add,coeff_X_pow,ite_eq_right h.ne',
    (degree_lt_iff_coeff_zero _ _).mp (row_degree _) i h.le,add_zero,
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt h)]

end UniqueCFT.Rigidity.Approx.Universal
end
