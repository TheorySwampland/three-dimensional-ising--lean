module

public import UniqueCFT.Entropy.Planar.Basis.Cofinal
public import UniqueCFT.Entropy.Planar.Basis.Stage

/-! Matrix approximation in the plane net. There is one sequence of
internal finite factors for each open bounded set, with no factor
decomposition of the underlying probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.System

open MeasureTheory Filter TopologicalSpace PulseWord.Algebra Set

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (X : System m μ ι) [Fact (m ≤ m₀)] [IsProbabilityMeasure μ]
    [SeparableSpace (Space m μ)] {i : ι} {A : Set ℂ}

theorem matrix (h : X.Regular i) : Nonempty (CountableMatrix (X.stage i)) :=
  (X.correction i).matrix (X.sub _) h.joined h.reference
    (X.mono (fun _ hx => hx.2)) (X.mono sdiff_subset) h.events

theorem approximable (h : ∀ i, X.Regular i) (hc : X.Cofinal A) :
    Approximable (X.net A) := by
  have := space_nontrivial m μ
  obtain ⟨t, ht, he⟩ := hc
  exact Planar.approximable (fun k => X.matrix (h (t k)))
    (fun k => X.stage_le (ht k)) (X.net_le_limitHull he)

/-- Locality and internal approximation, including the empty region. -/
theorem planarLocal (h : ∀ i, X.Regular i) (hne : ∀ i, (X.window i).Nonempty)
    (hc : ∀ i j, Disjoint (X.window i) (X.window j) →
      Commute (X.correction i).op (X.correction j).op)
    (he : ∀ A, IsOpen A → Bornology.IsBounded A → A.Nonempty → X.Cofinal A) :
    Sweep.PlanarLocal X.net := by
  apply X.planar_local hc
  intro A ho hb
  rcases A.eq_empty_or_nonempty with rfl | ha
  · exact X.empty_approximable hne
  · exact X.approximable h (he A ho hb ha)

/-- A geometric version, requiring only compact covering and inclusion
of nested reference stages. -/
theorem planarLocal_of_cover (h : ∀ i, X.Regular i) (hne : ∀ i, (X.window i).Nonempty)
    (hc : ∀ i j, Disjoint (X.window i) (X.window j) →
      Commute (X.correction i).op (X.correction j).op)
    (hm : ∀ i j, closure (X.window i) ⊆ X.core j → X.stage i ≤ X.stage j)
    (he : ∀ A, IsOpen A → Bornology.IsBounded A → A.Nonempty → X.CoversCompact A) :
    Sweep.PlanarLocal X.net :=
  X.planarLocal h hne hc fun A ho hb ha => X.cofinal_of_cover ho hb (he A ho hb ha) hm

end UniqueCFT.Entropy.Planar.System
end
