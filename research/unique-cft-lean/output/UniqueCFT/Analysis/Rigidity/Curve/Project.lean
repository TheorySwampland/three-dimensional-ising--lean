module

public import UniqueCFT.Analysis.Rigidity.Curve.RootTests

/-! Projection of a sign condition along the real roots of a
nonzero distinguished polynomial. A single finite family of analytic
tests on the base suffices, even when roots coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]

theorem project (p : ι → E → Polynomial ℝ) (k : ι → SignType)
    (hc : ∀ i n, AnalyticAt ℝ (fun y => (p i y).coeff n) 0)
    (hn : ∀ i, ∃ d : ℕ, ∀ y, (p i y).natDegree ≤ d)
    (F : E → Polynomial ℝ) (hF : ∀ n, AnalyticAt ℝ (fun y => (F y).coeff n) 0)
    (hN : ∃ d : ℕ, ∀ y, (F y).natDegree = d) (hz : ∀ y, F y ≠ 0) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) →
        (∃ t : ℝ, (F y).eval t = 0 ∧ ∀ i, sign ((p i y).eval t) = k i) →
          ∃ t : ℝ, (F z).eval t = 0 ∧ ∀ i, sign ((p i z).eval t) = k i := by
  obtain ⟨d,hd⟩ := hN
  obtain ⟨s,hs,he⟩ := root_tests F p k hF hc ⟨d,fun y => (hd y).le⟩ hn
  refine ⟨s,hs,?_⟩
  rintro y z h ⟨t,ht,hk⟩
  obtain ⟨u,hu,hk'⟩ := he y z h ⟨t,Multiset.mem_toFinset.mpr ((mem_roots (hz y)).mpr ht),hk⟩
  exact ⟨u,(mem_roots (hz z)).mp (Multiset.mem_toFinset.mp hu),hk'⟩

end UniqueCFT.Rigidity.Curve
end
