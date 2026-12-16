module

public import UniqueCFT.Entropy.Planar.Total
public import UniqueCFT.Entropy.Kosaki.GermSup

/-! Local generation of an L² record is stable under joining two
records, including when the generating statements hold only modulo
null sets of the ambient probability measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set Kosaki

variable {Ω : Type*} {m A B : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem indicator_of_inclusion (ha : A ≤ m₀) (s : Set Ω) (hs : MeasurableSet[A] s)
    (h : lpMeas ℝ ℝ A 2 μ ≤ lpMeas ℝ ℝ m 2 μ) :
    AEStronglyMeasurable[m] (s.indicator (fun _ => (1 : ℝ))) μ := by
  let x := indicatorConstLp 2 (ha _ hs) (measure_ne_top μ s) (1 : ℝ)
  have hx : x ∈ lpMeas ℝ ℝ A 2 μ := mem_lpMeas_indicatorConstLp ha hs _
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp (h hx)).congr indicatorConstLp_coeFn

theorem lpMeas_sup_le (ha : A ≤ m₀) (hb : B ≤ m₀) (hm : m ≤ m₀)
    (h : lpMeas ℝ ℝ A 2 μ ≤ lpMeas ℝ ℝ m 2 μ)
    (k : lpMeas ℝ ℝ B 2 μ ≤ lpMeas ℝ ℝ m 2 μ) :
    lpMeas ℝ ℝ (A ⊔ B) 2 μ ≤ lpMeas ℝ ℝ m 2 μ := by
  have : Fact (m ≤ m₀) := ⟨hm⟩
  apply lpMeas_le_of_pi (sup_le ha hb) generate_intersections pi_intersections
    (show univ ∈ intersections A B from
      ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, univ_inter _⟩)
  rintro _ ⟨s, t, hs, ht, rfl⟩ hst
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    (((indicator_of_inclusion ha s hs h).mul (indicator_of_inclusion hb t ht k)).congr ?_)
  refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
  filter_upwards with x
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy]

end UniqueCFT.Entropy.Planar
end
