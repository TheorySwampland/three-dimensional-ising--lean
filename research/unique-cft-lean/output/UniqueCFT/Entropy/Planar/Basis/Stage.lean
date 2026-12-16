module

public import UniqueCFT.Entropy.Planar.Basis.Units
public import UniqueCFT.Entropy.Planar.Support
public import UniqueCFT.Entropy.Planar.Reserve
public import UniqueCFT.Entropy.Planar.Partition.Generation

/-! Countable matrix units for the actual conditional update. Their
first diagonal projection is the local resampling operator on the
original Hilbert space, including the square-root density correction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter TopologicalSpace

variable {α : Type*} {m n v r : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    [Fact (m ≤ m₀)] [IsFiniteMeasure μ] [SeparableSpace (Space m μ)] {q : α → ℝ}
    (h : Correction m n μ q)
    (hv : v ≤ m) (hj : lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (v ⊔ n) 2 μ)
    (href : Reference μ v n r q) (hr : r ≤ n) (hrv : r ≤ v)
    (he : ∀ N : ℕ, ∃ s : Fin N → Set α, (∀ i, MeasurableSet[v] (s i)) ∧
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
      ∀ i t, MeasurableSet[n] t → μ (t ∩ s i) = 0 → μ t = 0)

include hv hj href hr hrv he

theorem units : ∃ u : CountableUnits (h.stage v), u.e 0 0 = h.op :=
  exists_countableUnits h.mem_stage h.starProjection (h.abelian href hr hrv)
    (h.full hv hj) (h.reserve hv he)

/-- The countable units and an abelian family of projections generate
the entire window algebra. -/
theorem matrix : Nonempty (CountableMatrix (h.stage v)) := by
  obtain ⟨u, hu⟩ := h.units hv hj href hr hrv he
  apply u.matrix_of_corner
  rw [hu]
  exact h.abelian href hr hrv

end UniqueCFT.Entropy.Planar.Correction
end
