module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quadrature for a continuous positive kernel

The finite-cell argument is adapted from Zhongpu Qiu's
[PacketQuadrature.lean](https://github.com/whyihaveyou/rp-rotation-lean/blob/d356bb2f5c5a5966d608cc900ccd372c81373389/MathlibProbe/PacketQuadrature.lean),
distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The approximants take values in a compact subset of the original metric space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NonzeroQFT

private theorem spectralPacket_integral_cells {X : Type*} [MeasurableSpace X]
    (q : SimpleFunc X X) (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) :
    (∫ x, g (q x) ∂μ) = ∑ i ∈ q.range, μ.real (q ⁻¹' {i}) * g i := by
  classical
  let F (i : X) := (q ⁻¹' {i}).indicator fun _ => g i
  have hrep (x : X) : g (q x) = ∑ i ∈ q.range, F i x := by
    rw [Finset.sum_eq_single (q x)]
    · simp [F]
    · intro i _ hi
      simp [F, hi.symm]
    · intro hx
      exact (hx (q.mem_range_self x)).elim
  simp_rw [hrep]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (g i)).indicator (q.measurableSet_fiber i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (∫ x, F i x ∂μ) = _ from integral_indicator_const _ (q.measurableSet_fiber i)]
    rfl

/-- A continuous real kernel with nonnegative finite Gram forms has a nonnegative
double integral on every nonempty compact window. -/
theorem spectralPacket_setIntegral_gram_nonneg {X : Type} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {s : Set X} (hs : IsCompact s)
    (hne : s.Nonempty) (K : X × X → ℝ) (hK : Continuous K)
    (hGram : ∀ (ι : Type) [Fintype ι] (x : ι → X) (c : ι → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * K (x i, x j)) :
    0 ≤ ∫ x in s, ∫ y in s, K (x,y) ∂μ ∂μ := by
  classical
  obtain ⟨o, ho⟩ := hne
  let ν := μ.restrict s
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hs.measure_lt_top (μ := μ)⟩
  let q (n : ℕ) := SimpleFunc.approxOn id measurable_id s o ho n
  have hq (n : ℕ) (x : X) : q n x ∈ s := SimpleFunc.approxOn_mem _ ho n x
  have hlim {x : X} (hx : x ∈ s) : Tendsto (fun n => q n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id ho (subset_closure hx)
  obtain ⟨B, hB⟩ := (hs.prod hs).exists_bound_of_continuousOn hK.continuousOn
  let F (n : ℕ) (z : X × X) := K (q n z.1, q n z.2)
  have hFm (n : ℕ) : Measurable (F n) := hK.measurable.comp
    (((q n).measurable.comp measurable_fst).prodMk ((q n).measurable.comp measurable_snd))
  have hb (n : ℕ) (z : X × X) : ‖F n z‖ ≤ B := hB _ ⟨hq _ _, hq _ _⟩
  have hmem : ∀ᵐ z ∂ν.prod ν, z ∈ s ×ˢ s :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hs.measurableSet.prod hs.measurableSet)).2 <|
      (ae_restrict_mem hs.measurableSet).mono fun _ hx =>
        (ae_restrict_mem hs.measurableSet).mono fun _ hy => ⟨hx, hy⟩
  have hFi (n : ℕ) : Integrable (F n) (ν.prod ν) :=
    (integrable_const B).mono' (hFm n).aestronglyMeasurable (ae_of_all _ (hb n))
  have hpos (n : ℕ) : 0 ≤ ∫ z, F n z ∂ν.prod ν := by
    rw [integral_prod _ (hFi n)]
    let c (i : X) := ν.real (q n ⁻¹' {i})
    change 0 ≤ ∫ x, ∫ y, K (q n x, q n y) ∂ν ∂ν
    have inner (x : X) : (∫ y, K (q n x, q n y) ∂ν) = ∑ j ∈ (q n).range, c j * K (q n x,j) :=
      spectralPacket_integral_cells (q n) ν (fun j => K (q n x, j))
    simp_rw [inner]
    rw [spectralPacket_integral_cells (q n) ν
      (fun i => ∑ j ∈ (q n).range, c j * K (i,j))]
    have h := hGram ((q n).range : Type) Subtype.val (fun i => c i.val)
    simpa only [← Finset.sum_coe_sort (q n).range, Finset.mul_sum, mul_assoc, c] using h
  have hconv : Tendsto (fun n => ∫ z, F n z ∂ν.prod ν) atTop (𝓝 (∫ z, K z ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hFm n).aestronglyMeasurable) (integrable_const B) (fun n => ae_of_all _ (hb n))
    filter_upwards [hmem] with z hz
    exact hK.continuousAt.tendsto.comp ((hlim hz.1).prodMk_nhds (hlim hz.2))
  have hi : Integrable K (ν.prod ν) :=
    (integrable_const B).mono' hK.aestronglyMeasurable (hmem.mono fun z hz => hB z hz)
  rw [← integral_prod _ hi]
  exact ge_of_tendsto' hconv hpos

end NonzeroQFT
