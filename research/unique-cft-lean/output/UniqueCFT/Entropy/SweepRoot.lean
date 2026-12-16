module

public import UniqueCFT.Entropy.SweepUnfold
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rooted conditional entropy at a disk tangent to the origin.
Averaging over the orientation removes the choice of outward normal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter Metric
variable {S : Finset Site → ℝ} {b r s : ℝ}

/-- A measurable radial unit vector, with an arbitrary value at the origin. -/
def direction (x : ℂ) : Circle := Circle.exp x.arg

theorem norm_mul_direction (x : ℂ) : (‖x‖ : ℂ) * direction x = x :=
  Complex.norm_mul_exp_arg_mul_I x

theorem measurable_direction : Measurable direction := by
  apply Circle.measurable_iff.mpr
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp Complex.measurable_arg).mul_const Complex.I)

/-- The observed sites of the open disk tangent at the origin with normal n,
in lattice coordinates with orientation a. -/
def tangentSites (a n : Circle) (r : ℝ) : Finset Site :=
  sites (a, (rotation a).symm ((r : ℂ) * n)) (ball 0 r)

theorem mem_tangentSites (a n : Circle) (r : ℝ) (i : Site) :
    i ∈ tangentSites a n r ↔ ‖rotation a (embed i) + (r : ℂ) * n‖ < r := by
  rw [tangentSites, mem_sites isBounded_ball, mem_ball, dist_zero_right]
  simp only [position, map_add, LinearIsometryEquiv.apply_symm_apply]

theorem zero_notMem_tangentSites (a n : Circle) (r : ℝ) : 0 ∉ tangentSites a n r := by
  rw [mem_tangentSites, not_lt]
  simpa [norm_mul] using le_abs_self r

theorem tangentSites_mono (a n : Circle) (hrs : r ≤ s) :
    tangentSites a n r ⊆ tangentSites a n s := by
  intro i hi
  rw [mem_tangentSites] at hi ⊢
  have he : rotation a (embed i) + (s : ℂ) * n =
      rotation a (embed i) + (r : ℂ) * n + ((s - r : ℝ) : ℂ) * n := by
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrs)]
  linarith

theorem tangentSites_rotate (a n : Circle) (r : ℝ) :
    tangentSites (n * a) n r = tangentSites a 1 r := by
  ext i
  rw [mem_tangentSites, mem_tangentSites]
  have he : rotation (n * a) (embed i) + (r : ℂ) * n =
      (n : ℂ) * (rotation a (embed i) + (r : ℂ) * (↑(1 : Circle) : ℂ)) := by
    rw [rotation_apply, Circle.coe_mul, rotation_apply, Circle.coe_one]
    ring
  rw [he, norm_mul, Circle.norm_coe, one_mul]

theorem measurable_tangentSites (r : ℝ) :
    Measurable (fun p : Circle × Circle => tangentSites p.1 p.2 r) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_tangentSites, rotation_apply]
  apply measurableSet_setOfPred.mp
  exact measurableSet_lt
    (((Circle.measurable_coe.comp measurable_fst).mul_const (embed i)).add
      (measurable_const.mul (Circle.measurable_coe.comp measurable_snd))).norm measurable_const

/-- Entropy increment at the root for fixed orientation and outward normal. -/
def root (S : Finset Site → ℝ) (r : ℝ) (a n : Circle) : ℝ :=
  increment S 0 (tangentSites a n r)

/-- The orientation-averaged rooted increment. -/
def rootMean (S : Finset Site → ℝ) (r : ℝ) : ℝ :=
  ∫ a, root S r a 1 ∂orientation

theorem measurable_root (S : Finset Site → ℝ) (r : ℝ) :
    Measurable (Function.uncurry (root S r)) :=
  (measurable_of_countable (increment S 0)).comp (measurable_tangentSites r)

theorem root_abs_le (hb : SiteBound S b) (r : ℝ) (a n : Circle) : |root S r a n| ≤ b :=
  hb _ _

theorem integrable_root (hb : SiteBound S b) (r : ℝ) (n : Circle) :
    Integrable (fun a => root S r a n) orientation :=
  Integrable.of_bound ((measurable_root S r).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable b
    (Eventually.of_forall (fun a => by rw [Real.norm_eq_abs]; exact root_abs_le hb _ a _))

theorem integral_root (S : Finset Site → ℝ) (r : ℝ) (n : Circle) :
    (∫ a, root S r a n ∂orientation) = rootMean S r := by
  rw [← integral_mul_left_eq_self (fun a => root S r a n) n]
  simp only [root, tangentSites_rotate, rootMean]

theorem rootMean_antitone (h : Submodular S) (hb : SiteBound S b) : Antitone (rootMean S) := by
  intro r s hrs
  exact integral_mono (integrable_root hb s 1) (integrable_root hb r 1) fun a =>
    h.increment_antitone (tangentSites_mono a 1 hrs) (zero_notMem_tangentSites a 1 s)

theorem rootMean_abs_le (hb : SiteBound S b) (r : ℝ) : |rootMean S r| ≤ b := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono (integrable_root hb r 1).abs (integrable_const b)
    (fun a => root_abs_le hb r a 1)

end UniqueCFT.Entropy.Sweep
end
