module

public import StressTensor.IsingIII.WardCharge.Surface.Ball.Support
public import Mathlib.MeasureTheory.Measure.Support
import StressTensor.IsingIII.WardCharge.Surface.Polar
import Mathlib.MeasureTheory.Measure.Regular

/-! The area pushed forward from the Euclidean sphere has exactly the
physical boundary as its support. Its Gauss integral uses the geometric
normal, with the square of the radius retained in the measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Set
open scoped Topology ENNReal

variable {r : ℝ}

private theorem sphere_continuous (o : Point 2) (r : ℝ) : Continuous (point o r) :=
  (point_continuous o).comp (continuous_const.prodMk continuous_id)

theorem point_embedding (o : Point 2) (hr : 0 < r) : MeasurableEmbedding (point o r) := by
  refine ((sphere_continuous o r).isClosedEmbedding ?_).measurableEmbedding
  intro w v h
  have he := congrArg (outward o r) h
  rw [outward_point o hr, outward_point o hr] at he
  exact Subtype.ext (congrArg (WithLp.toLp 2) he)

instance boundaryFinite (o : Point 2) (r : ℝ) : IsFiniteMeasure (boundaryMeasure o r) where
  measure_univ_lt_top := by
    rw [boundaryMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem boundary_regular (o : Point 2) (r : ℝ) : (boundaryMeasure o r).Regular :=
  inferInstance

/-- The physical surface area is unnormalized. -/
theorem boundary_mass (o : Point 2) (r : ℝ) :
    (boundaryMeasure o r).real univ = 4 * Real.pi * r ^ 2 := by
  rw [boundaryMeasure, Measure.real, smul_apply, smul_eq_mul,
    Measure.map_apply (sphere_continuous o r).measurable MeasurableSet.univ,
    preimage_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ← Measure.real, area_univ, mul_comm]

theorem boundary_ae (o : Point 2) (hr : 0 < r) :
    ∀ᵐ u ∂boundaryMeasure o r, u ∈ frontier (interiorSet o r) := by
  rw [ae_iff]
  change boundaryMeasure o r (frontier (interiorSet o r))ᶜ = 0
  rw [boundaryMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (sphere_continuous o r).measurable isClosed_frontier.isOpen_compl.measurableSet,
    ← point_range o hr]
  simp

/-- Every neighborhood of a point of the frontier contains positive
surface area, and all points outside it have a null neighborhood. -/
theorem boundary_support (o : Point 2) (hr : 0 < r) :
    (boundaryMeasure o r).support = frontier (interiorSet o r) := by
  refine Set.Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_frontier (boundary_ae o hr)) ?_
  rw [Measure.support_eq_forall_isOpen, ← point_range o hr]
  rintro _ ⟨w,rfl⟩ s hs ho
  rw [boundaryMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (sphere_continuous o r).measurable ho.measurableSet]
  let : area.IsOpenPosMeasure := by unfold area; infer_instance
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
    (area.measure_pos_of_mem_nhds ((sphere_continuous o r).tendsto w (ho.mem_nhds hs))).ne')

theorem outward_unit (o : Point 2) (hr : 0 < r) :
    ∀ᵐ u ∂boundaryMeasure o r, radius (outward o r u) = 1 := by
  filter_upwards [boundary_ae o hr] with u hu
  rw [← point_range o hr] at hu
  obtain ⟨w,rfl⟩ := hu
  rw [outward_point o hr, normal_radius]

/-- An angular change of variables also applies to functions with
unrestricted values off the physical sphere. -/
theorem boundary_change (o : Point 2) (hr : 0 < r) (H : Point 2 → ℝ) :
    (∫ u, H u ∂boundaryMeasure o r) = r ^ 2 * ∫ w, H (point o r w) ∂area := by
  rw [boundaryMeasure, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul, (point_embedding o hr).integral_map]

theorem boundary_integral (o : Point 2) (hr : 0 < r)
    {F : Point 2 → Point 2} (hF : Continuous F) :
    (∫ u, F u ⬝ᵥ outward o r u ∂boundaryMeasure o r) =
      r ^ 2 * ∫ w, F (point o r w) ⬝ᵥ normal w ∂area := by
  rw [boundaryMeasure, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul, integral_map (sphere_continuous o r).aemeasurable
      (hF.dotProduct (outward_continuous o r)).aestronglyMeasurable]
  simp only [outward_point o hr]

/-- The divergence formula in angular coordinates supplies precisely
the remaining field law of the geometric region. -/
theorem region_of_gauss (o : Point 2) (hr : 0 < r)
    (h : ∀ F : Point 2 → Point 2, ContDiff ℝ 1 F → HasCompactSupport F →
      (∫ u in interiorSet o r, divField F u) =
        r ^ 2 * ∫ w, F (point o r w) ⬝ᵥ normal w ∂area) :
    IsGaussRegion (interiorSet o r) (boundaryMeasure o r) (outward o r) where
  isOpen := interior_open o r
  compact := closure_compact o hr
  finite := boundaryFinite o r
  boundary := boundary_ae o hr
  measurable := (outward_continuous o r).aestronglyMeasurable
  unit := outward_unit o hr
  gauss F hF hc := (h F hF hc).trans (boundary_integral o hr hF.continuous).symm

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
