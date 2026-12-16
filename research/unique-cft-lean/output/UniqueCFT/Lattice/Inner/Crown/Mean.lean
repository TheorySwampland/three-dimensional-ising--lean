module

public import UniqueCFT.Entropy.Inner.Crown.Label
public import UniqueCFT.Lattice.Inner.Polygon.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unweighted root difference on the common arc. Its elementary
area bound is only used for local integrability, before taking the
uniform average in the inradius label. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open MeasureTheory Set Real QFTModel.Ising3D
open Entropy Entropy.Sweep Entropy.Sweep.Inner.Polygon
open Geometry.Polygon Geometry.Crown
open scoped Interval

def rawSeam (ν : CriticalState) (n : ℕ) (r X : ℝ) :=
  seamCost (planeEntropy ν) r (extent n r X) (rounded n (extent n r X) r) (cut n)

def labelSeam (ν : CriticalState) (n : ℕ) (v r x : ℝ) :=
  rawSeam ν n r (abscissa n v r x)

def meanSeam (ν : CriticalState) (n : ℕ) (v r : ℝ) :=
  ∫ x, labelSeam ν n v r x ∂uniform.law.toMeasure

def areaRate (n : ℕ) := volume.real (Ioo (0:ℝ) (cut n)) * (2*log 2)

variable (ν : CriticalState) {v r x N X : ℝ} {n : ℕ}

theorem areaRate_nonneg (n : ℕ) : 0 ≤ areaRate n :=
  mul_nonneg measureReal_nonneg (mul_nonneg zero_le_two (log_nonneg one_le_two))

theorem rawSeam_bound (n : ℕ) (r X : ℝ) : ‖rawSeam ν n r X‖ ≤ areaRate n * r^2 := by
  let l := extent n r X
  let T := tube r (-l) 0
  let A := rounded n l r
  let m := volume.restrict (Ioo (0:ℝ) (cut n))
  have hh (θ : ℝ) : ‖seamDensity (planeEntropy ν) r l A θ‖ ≤ 2*log 2*r^2 := by
    rw [seamDensity,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm (2*log 2)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (rootCost_bound (planeEntropy_siteBound ν) T _)
      (rootCost_bound (planeEntropy_siteBound ν) A _)
  have hi := norm_integral_le_of_norm_le (μ := m)
    (f := seamDensity (planeEntropy ν) r l A) (integrable_const (2*log 2*r^2))
    (.of_forall hh)
  refine hi.trans_eq ?_
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,areaRate,← mul_assoc]
  rfl

theorem rawSeam_nonneg (hn : 256 ≤ n) (h : 0 ≤ extent n r X) :
    0 ≤ rawSeam ν n r X :=
  integral_nonneg (seamDensity_nonneg (planeStripEntropy ν) (open_rounded _ _ _)
    (tube_subset_rounded (by omega) h _))

theorem rawSeam_measurable (hn : 256 ≤ n) :
    Measurable (fun p : ℝ × ℝ => rawSeam ν n p.1 p.2) :=
  measurable_seamCost _ (by omega : 0 < n)
    (show Continuous (fun p : ℝ × ℝ => extent n p.1 p.2) by unfold extent; fun_prop)
    continuous_fst _

theorem labelSeam_measurable (hn : 256 ≤ n) (v : ℝ) :
    Measurable (fun p : ℝ × ℝ => labelSeam ν n v p.1 p.2) := by
  unfold labelSeam rawSeam
  exact measurable_seamCost _ (by omega : 0 < n)
    (show Continuous (fun p : ℝ × ℝ => extent n p.1 (abscissa n v p.1 p.2)) by
      unfold extent abscissa side radius
      fun_prop) continuous_fst _

theorem meanSeam_measurable (hn : 256 ≤ n) (v : ℝ) : Measurable (meanSeam ν n v) :=
  (labelSeam_measurable ν hn v).stronglyMeasurable.integral_prod_right.measurable

theorem labelSeam_integrable (hn : 256 ≤ n) (v r : ℝ) :
    Integrable (labelSeam ν n v r) uniform.law.toMeasure :=
  Integrable.of_bound ((labelSeam_measurable ν hn v).comp
    (measurable_const (a := r) |>.prodMk measurable_id)).aestronglyMeasurable
    (areaRate n * r^2) (.of_forall fun _ => rawSeam_bound ν n r _)

theorem meanSeam_bound (n : ℕ) (v r : ℝ) :
    ‖meanSeam ν n v r‖ ≤ areaRate n * r^2 := by
  have h := norm_integral_le_of_norm_le (μ := uniform.law.toMeasure)
    (f := labelSeam ν n v r) (integrable_const (areaRate n * r^2))
    (.of_forall fun _ => rawSeam_bound ν n r _)
  rwa [integral_const,probReal_univ,one_smul] at h

theorem labelSeam_nonneg (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) (hx : x ∈ Icc lo hi) : 0 ≤ labelSeam ν n v r x := by
  apply rawSeam_nonneg ν hn
  rw [extent_abscissa]
  exact le_trans (by positivity) (side_bounds hn hv hl hx hr).1

theorem meanSeam_nonneg (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (r : ℝ) (hr : 0 < r) : 0 ≤ meanSeam ν n v r :=
  integral_nonneg_of_ae (uniform.support.mono fun _ hx => labelSeam_nonneg ν hn hv hl hr hx)

theorem labelSeam_eq (n : ℕ) (v r x : ℝ) :
    labelSeam ν n v r x = seamCost (planeEntropy ν) r (side n (radius n v x r) r)
      (rounded n (side n (radius n v x r) r) r) (cut n) := by
  rw [labelSeam,rawSeam,extent_abscissa]

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
