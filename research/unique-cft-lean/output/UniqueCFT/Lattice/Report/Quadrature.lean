module

public import UniqueCFT.Lattice.Report.Signed
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Tactic.Linarith

/-! Positive finite quadrature for a probability measure. Null cells
are discarded. The resulting exact formula applies to arbitrary real
functions on the finite image, without a measurability hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Quadrature

open MeasureTheory Filter
open scoped Classical Topology

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  (q : SimpleFunc E E)

def nodes : Finset E :=
  q.range.filter (fun z => 0 < μ.real (q ⁻¹' {z}))

private theorem sample_expansion (f : E → ℝ) (x : E) : f (q x) = ∑ z ∈ q.range, (q ⁻¹' {z}).indicator (fun _ => f z) x := by
  rw [Finset.sum_eq_single (q x)]
  · rw [Set.indicator_of_mem (show x ∈ q ⁻¹' {q x} from rfl)]
  · exact fun z _ h => Set.indicator_of_notMem (show x ∉ q ⁻¹' {z} from Ne.symm h) _
  · exact fun h => (h (q.mem_range_self x)).elim

theorem integrable_sample (f : E → ℝ) : Integrable (fun x => f (q x)) μ := by
  simp_rw [sample_expansion q f]
  exact integrable_finsetSum _ fun z _ => (integrable_const _).indicator (q.measurableSet_fiber z)

theorem sample_sum (f : E → ℝ) :
    (∫ x, f (q x) ∂μ) = ∑ z ∈ nodes μ q, μ.real (q ⁻¹' {z}) * f z := by
  simp_rw [sample_expansion q f]
  rw [integral_finsetSum _ (fun z _ => (integrable_const _).indicator (q.measurableSet_fiber z))]
  simp_rw [integral_indicator_const _ (q.measurableSet_fiber _), smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro z hz hn
  have hh : μ.real (q ⁻¹' {z}) ≤ 0 := le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hz, hp⟩)
  rw [le_antisymm hh measureReal_nonneg, zero_mul]

def weights : Law ↥(nodes μ q) where
  mass z := μ.real (q ⁻¹' {z.val})
  positive z := (Finset.mem_filter.mp z.property).2
  total := by
    rw [Finset.sum_coe_sort (nodes μ q) (fun z => μ.real (q ⁻¹' {z}))]
    simpa using (sample_sum μ q (fun _ => 1)).symm

theorem formula (f : E → ℝ) :
    (∫ x, f (q x) ∂μ) = (weights μ q).mean (fun z => f z.val) := by
  rw [sample_sum]
  exact (Finset.sum_coe_sort (nodes μ q) (fun z => μ.real (q ⁻¹' {z}) * f z)).symm

end UniqueCFT.Report.Quadrature
end
