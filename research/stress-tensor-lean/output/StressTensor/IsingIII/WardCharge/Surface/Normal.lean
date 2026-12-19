module

public import StressTensor.IsingIII.WardCharge.Surface.Region
import StressTensor.IsingIII.WardCharge.Surface.Geometry

/-! Regularity of the boundary and volume integrands in the geometric
Gauss law. Continuity of the field suffices for the normal trace. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {U : Set (Point 2)} {S : Measure (Point 2)} {N F : Point 2 → Point 2}

/-- The compact closure bounds the field. The outward normal needs to be
measurable and unit length only almost everywhere for the boundary law. -/
theorem IsGaussRegion.normal_integrable (hU : IsGaussRegion U S N) (hF : Continuous F) :
    Integrable (fun u => F u ⬝ᵥ N u) S := by
  let : IsFiniteMeasure S := hU.finite
  obtain ⟨C, hC⟩ := hU.compact.bddAbove_image (radius_continuous.comp hF).continuousOn
  have hd : Continuous (fun v : Point 2 × Point 2 => v.1 ⬝ᵥ v.2) :=
    continuous_fst.dotProduct continuous_snd
  refine Integrable.of_bound (hd.comp_aestronglyMeasurable
    (hF.aestronglyMeasurable.prodMk hU.measurable)) C ?_
  filter_upwards [hU.boundary, hU.unit] with u hu hn
  have h := norm_inner_le_norm (𝕜 := ℝ)
    (WithLp.toLp 2 (N u) : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (F u))
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    star_trivial, ← radius_eq_norm, ← radius_eq_norm, hn, one_mul] at h
  exact h.trans (hC ⟨u, frontier_subset_closure hu, rfl⟩)

/-- The coordinate divergence of a C¹ field is continuous. -/
theorem divField_continuous (hF : ContDiff ℝ 1 F) : Continuous (divField F) :=
  continuous_finsetSum _ fun i _ =>
    ((contDiff_pi.mp hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const

end StressTensor.IsingIII.WardCharge.Surface
