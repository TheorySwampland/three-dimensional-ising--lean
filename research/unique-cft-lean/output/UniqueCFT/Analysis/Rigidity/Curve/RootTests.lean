module

public import UniqueCFT.Analysis.Rigidity.Curve.RootCauchy
public import UniqueCFT.Analysis.Rigidity.Curve.IndexTests

/-! A finite analytic sign test transfers the existence of a real
root satisfying any finite list of prescribed signs. The Cauchy index
computes the weighted counts used in the recursive sign filter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {p : E → ℝ[X]} {q : ι → E → ℝ[X]}

theorem AnalyticPoly.root_tests (hp : AnalyticPoly p) (hq : ∀ i, AnalyticPoly (q i))
    (k : ι → SignType) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) →
        (∃ x ∈ (p y).roots.toFinset, ∀ i, sign ((q i y).eval x) = k i) →
          ∃ x ∈ (p z).roots.toFinset, ∀ i, sign ((q i z).eval x) = k i := by
  refine root_tests_of_query ?_ hq k
  intro w hw
  exact query_of_index (p := p) (w := w) (hp.index_tests (hp.derivative.mul hw))

theorem root_tests (p : E → ℝ[X]) (q : ι → E → ℝ[X]) (k : ι → SignType)
    (hp : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) 0)
    (hq : ∀ i n, AnalyticAt ℝ (fun y => (q i y).coeff n) 0)
    (hn : ∃ d : ℕ, ∀ y, (p y).natDegree ≤ d)
    (hm : ∀ i, ∃ d : ℕ, ∀ y, (q i y).natDegree ≤ d) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) →
        (∃ x ∈ (p y).roots.toFinset, ∀ i, sign ((q i y).eval x) = k i) →
          ∃ x ∈ (p z).roots.toFinset, ∀ i, sign ((q i z).eval x) = k i :=
  AnalyticPoly.root_tests ⟨hp,hn⟩ (fun i => ⟨hq i,hm i⟩) k

end UniqueCFT.Rigidity.Curve
end
