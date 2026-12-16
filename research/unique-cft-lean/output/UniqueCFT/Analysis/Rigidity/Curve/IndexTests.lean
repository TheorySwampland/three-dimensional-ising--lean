module

public import UniqueCFT.Analysis.Rigidity.Curve.Index
public import UniqueCFT.Analysis.Rigidity.Curve.IndexReduce

/-! Analytic sign tests for the real Cauchy index. At each
specialization, interchange the two arguments if necessary,
then eliminate one term without dividing by a parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bounded_tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) : IndexBound E N := by
  induction N with
  | zero =>
    intro p q _ _
    exact ⟨∅,by simp,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    intro p q hp hq
    refine ((hp.tests.pair hq.tests).pair ((ih.ordered hp hq).pair (ih.ordered hq hp))).mono ?_
    rintro y z ⟨⟨h₁,h₂⟩,h₃,h₄⟩ hs
    rcases le_total (p y).natDegree (q y).natDegree with h|h
    · exact h₃ h (Nat.le_of_lt_succ hs)
    have ht := h₄ h (by omega)
    have he := index_swap (p y) (q y)
    rw [ht,h₁.degree_eq,h₂.degree_eq,h₁.leading,h₂.leading,←index_swap] at he
    exact add_right_cancel he

theorem AnalyticPoly.index_tests {p q : E → ℝ[X]} (hp : AnalyticPoly p) (hq : AnalyticPoly q) :
    Tests (fun y z => index (p y) (q y) = index (p z) (q z)) := by
  obtain ⟨m,hm⟩ := hp.bound
  obtain ⟨n,hn⟩ := hq.bound
  exact (bounded_tests E (m+n+1) _ _ hp hq).mono fun y _ h =>
    h (Nat.lt_succ_iff.mpr (add_le_add (hm y) (hn y)))

theorem index_tests (p q : E → ℝ[X])
    (hp : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) 0)
    (hq : ∀ n, AnalyticAt ℝ (fun y => (q y).coeff n) 0)
    (hn : ∃ d : ℕ, ∀ y, (p y).natDegree ≤ d)
    (hm : ∃ d : ℕ, ∀ y, (q y).natDegree ≤ d) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) →
        index (p y) (q y) = index (p z) (q z) :=
  AnalyticPoly.index_tests (p := p) (q := q) ⟨hp,hn⟩ ⟨hq,hm⟩

end UniqueCFT.Rigidity.Curve
end
