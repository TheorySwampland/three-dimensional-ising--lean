module

public import UniqueCFT.Observation.Overlap.Product
public import UniqueCFT.Observation.Signal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finite Gaussian realization of a window overlap. The auxiliary
space has one orthogonal coordinate for each cell of positive measure,
so it also covers arbitrary measurable masks and the empty window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory Observation
open scoped RealInnerProductSpace Classical

variable {X V : Type*} [MeasurableSpace X] [Fintype V]

/-- Window mass of the cell sampled at one site. -/
def cellWeight (μ : Measure X) (r : X → V) (i : V) : ℝ :=
  μ.real {x | r x = i}

omit [Fintype V] in
theorem cellWeight_nonneg (μ : Measure X) (r : X → V) (i : V) :
    0 ≤ cellWeight μ r i := measureReal_nonneg

/-- Only the cells seen by this particular window. -/
def activeSites (μ : Measure X) (r : X → V) : Finset V :=
  Finset.univ.filter fun i => 0 < cellWeight μ r i

variable {μ : Measure X} {r : X → V} {q d : ℝ}

theorem mem_activeSites {i : V} : i ∈ activeSites μ r ↔ 0 < cellWeight μ r i := by
  simp only [activeSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every active cell has a representative satisfying a prescribed
almost-everywhere property of the window. -/
theorem activeSites_witness (i : ↥(activeSites μ r)) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∃ x, r x = i.val ∧ P x := by
  have he : μ {x | r x = i.val} ≠ 0 := by
    intro he
    have ht := mem_activeSites.mp i.property
    simp only [cellWeight, measureReal_def, he, ENNReal.toReal_zero, lt_self_iff_false] at ht
  exact Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae h)

/-- Inner product space of the independent Gaussian coordinates. -/
abbrev CellSpace (μ : Measure X) (r : X → V) :=
  EuclideanSpace ℝ ↥(activeSites μ r)

/-- The strength d is the desired overlap multiplier, q the squared
normalization of a single sampled spin. -/
def cellDirection (μ : Measure X) (r : X → V) (d q : ℝ)
    (i : ↥(activeSites μ r)) : CellSpace μ r :=
  Real.sqrt (d * cellWeight μ r i.val / q) • EuclideanSpace.basisFun _ ℝ i

theorem cellDirection_orthogonal (μ : Measure X) (r : X → V) (d q : ℝ) :
    Signal.Orthogonal (cellDirection μ r d q) := by
  have hb : Signal.Orthogonal (EuclideanSpace.basisFun ↥(activeSites μ r) ℝ) :=
    (EuclideanSpace.basisFun _ ℝ).orthonormal.2
  exact hb.smul _

theorem cellDirection_sq (hd : 0 ≤ d) (hq : 0 < q) (i : ↥(activeSites μ r)) :
    ‖cellDirection μ r d q i‖ ^ 2 = d * cellWeight μ r i.val / q := by
  rw [cellDirection, norm_smul, OrthonormalBasis.norm_eq_one, mul_one,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt
      (div_nonneg (mul_nonneg hd (cellWeight_nonneg _ _ _)) hq.le)]

variable [MeasurableSpace V] [MeasurableSingletonClass V] [IsFiniteMeasure μ]

/-- Integrate any finite table by summing over the active cells. -/
theorem integral_activeSites (μ : Measure X) [IsFiniteMeasure μ] (hr : Measurable r)
    (f : V → ℝ) :
    (∫ x, f (r x) ∂μ) = ∑ i : ↥(activeSites μ r), cellWeight μ r i.val * f i.val := by
  have hi : Integrable f (μ.map r) := Integrable.of_finite
  rw [← integral_map hr.aemeasurable hi.aestronglyMeasurable, integral_fintype hi,
    Finset.sum_coe_sort _ (fun i => cellWeight μ r i * f i)]
  have he (i : V) : (μ.map r).real {i} = cellWeight μ r i := by
    rw [measureReal_def, Measure.map_apply hr (measurableSet_singleton _)]
    rfl
  simp only [he, smul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi'
  have hz := le_antisymm (not_lt.mp (mt mem_activeSites.mpr hi')) (cellWeight_nonneg _ _ _)
  rw [hz, zero_mul]

/-- The conditional overlap is the Gram matrix of the auxiliary report,
with no contribution from cells disjoint from the window. -/
theorem cellDirection_inner {Ω : Type*} (σ : V → Ω → ℝ) (hr : Measurable r)
    (hd : 0 ≤ d) (hq : 0 < q) (s t : Ω) :
    let S := Signal.linear (cellDirection μ r d q) (fun i => σ i.val)
    ⟪S s, S t⟫ = d * windowProduct μ
      (fun ω x => σ (r x) ω / Real.sqrt q) s t := by
  dsimp only
  rw [(cellDirection_orthogonal μ r d q).inner_linear_linear, windowProduct,
    integral_activeSites μ hr (fun i => σ i s / Real.sqrt q * (σ i t / Real.sqrt q)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cellDirection_sq hd hq, div_mul_div_comm, Real.mul_self_sqrt hq.le]
  ring

end UniqueCFT.Overlap
end
