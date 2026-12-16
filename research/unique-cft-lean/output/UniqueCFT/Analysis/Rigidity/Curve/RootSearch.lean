module

public import UniqueCFT.Analysis.Rigidity.Curve.RootFilter

/-! Simultaneous sign determination without a choice of roots. Each
new condition requires the previous weighted sum and the sums with
one or two extra factors of its polynomial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial Finset SignType
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

def SignKnown (h : E → ℝ) : Prop :=
  ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
    ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) → h y = h z

theorem SignKnown.isolate {a b c : E → ℝ} (ha : SignKnown a) (hb : SignKnown b)
    (hc : SignKnown c) (k : SignType) :
    SignKnown (fun y => Curve.isolate k (a y) (b y) (c y)) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  obtain ⟨u,hu,hg⟩ := hc
  refine ⟨s ∪ t ∪ u,?_,?_⟩
  · intro f h
    rcases mem_union.mp h with h|h
    · exact (mem_union.mp h).elim (hs f) (ht f)
    exact hu f h
  intro y z h
  dsimp only
  rw [he y z (fun f h' => h f (mem_union_left _ (mem_union_left _ h'))),
    hf y z (fun f h' => h f (mem_union_left _ (mem_union_right _ h'))),
    hg y z (fun f h' => h f (mem_union_right _ h'))]

variable {p : E → ℝ[X]} {q : ι → E → ℝ[X]}

theorem query_known
    (hp : ∀ w : E → ℝ[X], AnalyticPoly w →
      SignKnown (fun y => ∑ x ∈ (p y).roots.toFinset, (sign ((w y).eval x) : ℝ)))
    (hq : ∀ i, AnalyticPoly (q i)) (k : ι → SignType) (s : Finset ι)
    {w : E → ℝ[X]} (hw : AnalyticPoly w) :
    SignKnown (fun y => query (p y) (fun i => q i y) k s (w y)) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [query_empty]
    exact hp w hw
  | @insert i s _ ih =>
    simp only [query_insert]
    exact (ih hw).isolate (ih (hw.mul (hq i))) (ih ((hw.mul (hq i)).mul (hq i))) (k i)

theorem root_tests_of_query [Fintype ι]
    (hp : ∀ w : E → ℝ[X], AnalyticPoly w →
      SignKnown (fun y => ∑ x ∈ (p y).roots.toFinset, (sign ((w y).eval x) : ℝ)))
    (hq : ∀ i, AnalyticPoly (q i)) (k : ι → SignType) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, AnalyticAt ℝ f 0) ∧
      ∀ y z : E, (∀ f ∈ s, sign (f y) = sign (f z)) →
        (∃ x ∈ (p y).roots.toFinset, ∀ i, sign ((q i y).eval x) = k i) →
          ∃ x ∈ (p z).roots.toFinset, ∀ i, sign ((q i z).eval x) = k i := by
  obtain ⟨s,hs,he⟩ := query_known hp hq k univ AnalyticPoly.one
  refine ⟨s,hs,fun y z h hz => ?_⟩
  exact (query_pos (p z) (fun i => q i z) k).mp
    (((query_pos (p y) (fun i => q i y) k).mpr hz).trans_eq (he y z h))

end UniqueCFT.Rigidity.Curve
end
