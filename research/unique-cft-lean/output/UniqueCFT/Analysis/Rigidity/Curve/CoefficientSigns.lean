module

public import UniqueCFT.Analysis.Rigidity.Curve.AnalyticPoly

/-! Finite tests by signs of analytic functions are stable under
finite conjunction. Signs of polynomial coefficients determine
the specialized degree and the sign of the leading coefficient,
including the identically zero specialization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tests (R : E → E → Prop) : Prop :=
  ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
    ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) → R y z

namespace Tests

variable {P Q : E → E → Prop}

theorem mono (h : Tests P) (h' : ∀ y z, P y z → Q y z) : Tests Q := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨s,hs,fun y z he => h' _ _ (ht y z he)⟩

theorem pair (h : Tests P) (g : Tests Q) : Tests (fun y z => P y z ∧ Q y z) := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨t,ht',hu⟩ := g
  refine ⟨s ∪ t,fun f hf => ?_,fun y z he => ⟨?_,?_⟩⟩
  · exact (Finset.mem_union.mp hf).elim (hs f) (ht' f)
  · exact ht _ _ fun f hf => he f (Finset.mem_union_left _ hf)
  · exact hu _ _ fun f hf => he f (Finset.mem_union_right _ hf)

theorem finite {ι : Type*} (s : Finset ι) (P : ι → E → E → Prop)
    (h : ∀ i ∈ s, Tests (P i)) : Tests (fun y z => ∀ i ∈ s, P i y z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    have ht := (h i (Finset.mem_insert_self _ _)).pair
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
    exact ht.mono fun _ _ he j hj => (Finset.mem_insert.mp hj).elim
      (fun hij => hij.symm ▸ he.1) (he.2 j)

end Tests

def Matches (p q : ℝ[X]) : Prop := ∀ n, sign (p.coeff n) = sign (q.coeff n)

namespace Matches

variable {p q : ℝ[X]}

theorem symm (h : Matches p q) : Matches q p := fun n => (h n).symm

theorem coeff_zero (h : Matches p q) (n : ℕ) : p.coeff n = 0 ↔ q.coeff n = 0 := by
  rw [←sign_eq_zero_iff,h,sign_eq_zero_iff]

theorem is_zero (h : Matches p q) : p = 0 ↔ q = 0 := by
  constructor
  · rintro rfl
    exact AddMonoidAlgebra.ext (Finsupp.ext fun n => ((h.coeff_zero n).mp (Polynomial.coeff_zero _)).trans
      (Polynomial.coeff_zero _).symm)
  rintro rfl
  exact AddMonoidAlgebra.ext (Finsupp.ext fun n => ((h.coeff_zero n).mpr (Polynomial.coeff_zero _)).trans
    (Polynomial.coeff_zero _).symm)

theorem degree_le (h : Matches p q) : p.natDegree ≤ q.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    (h.coeff_zero n).mpr (coeff_eq_zero_of_natDegree_lt hn)

theorem degree_eq (h : Matches p q) : p.natDegree = q.natDegree :=
  le_antisymm h.degree_le h.symm.degree_le

theorem leading (h : Matches p q) : sign p.leadingCoeff = sign q.leadingCoeff := by
  rw [←coeff_natDegree,←coeff_natDegree,h.degree_eq,h]

end Matches

theorem AnalyticPoly.tests {p : E → ℝ[X]} (hp : AnalyticPoly p) :
    Tests (fun y z => Matches (p y) (p z)) := by
  obtain ⟨d,hd⟩ := hp.bound
  let f := fun (n : ℕ) (x : E) => (p x).coeff n
  refine ⟨(Finset.range (d+1)).image f,?_,?_⟩
  · intro g hg
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hg
    exact hp.analytic n
  intro y z he n
  rcases le_or_gt n d with hn|hn
  · exact he (f n) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn)))
  rw [coeff_eq_zero_of_natDegree_lt ((hd y).trans_lt hn),
    coeff_eq_zero_of_natDegree_lt ((hd z).trans_lt hn)]

end UniqueCFT.Rigidity.Curve
end
