module

public import UniqueCFT.Lattice.Inner.Crown.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison of the probability measure on the label with Lebesgue
measure on the separation coordinate X. No measurability statement
about a selected interval of radii is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open Filter MeasureTheory Set Real QFTModel.Ising3D
open Entropy Entropy.Sweep Entropy.Sweep.Inner.Polygon
open Geometry.Polygon Geometry.Crown
open scoped Interval

variable (ν : CriticalState) {v r x N X : ℝ} {n : ℕ}

theorem abscissa_average (hn : 256 ≤ n) (hv : 0 < v) (hr : 0 < r) :
    (sideSpeed n v r/2 * (1/48)) * meanSeam ν n v r =
      ∫ X in Icc (abscissa n v r lo) (abscissa n v r hi), rawSeam ν n r X := by
  have h : (hi-lo) * meanSeam ν n v r = ∫ x in lo..hi, labelSeam ν n v r x :=
    uniformLabel.integral ordered _
  rw [width] at h
  rw [mul_assoc,h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (abscissa_mono hn hv hr ordered.le),abscissa_eq n v r lo,abscissa_eq n v r hi,
    ← intervalIntegral.smul_integral_comp_add_mul, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [labelSeam,abscissa_eq]

theorem cross_integrable (hn : 256 ≤ n) (N r : ℝ) :
    IntegrableOn (rawSeam ν n r) (crossSection n N) := by
  unfold crossSection
  have hm : Measurable (rawSeam ν n r) :=
    (rawSeam_measurable ν hn).comp ((measurable_const (a := r)).prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable (areaRate n * r^2)
    (.of_forall fun _ => rawSeam_bound ν n r _)

theorem abscissa_bound (hn : 256 ≤ n) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hN : 0 < N) (hr : r ∈ Icc N (2*N)) :
    N * (meanSeam ν n v r / r) ≤
      (n:ℝ) * ∫ X in crossSection n N, rawSeam ν n r X / r := by
  have hp := hN.trans_le hr.1
  have hs : Icc (abscissa n v r lo) (abscissa n v r hi) ⊆ crossSection n N :=
    Icc_subset_Icc
      (abscissa_mem hn hv hl hN hr (show lo ∈ Icc lo hi from ⟨le_rfl,ordered.le⟩)).1
      (abscissa_mem hn hv hl hN hr (show hi ∈ Icc lo hi from ⟨ordered.le,le_rfl⟩)).2
  have he := setIntegral_mono_set (cross_integrable ν hn N r)
    ((ae_restrict_mem (show MeasurableSet (crossSection n N) from measurableSet_Icc)).mono
      fun _ hx => rawSeam_nonneg ν hn (extent_nonneg hn hr hx))
    (Eventually.of_forall fun _ h => hs h)
  rw [← abscissa_average ν hn hv.1 hp] at he
  rw [integral_div,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr.1.trans (label_mass hn hv.1 hl hp))
    (meanSeam_nonneg ν hn hv.1 hl r hp)

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
