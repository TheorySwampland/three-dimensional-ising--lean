module

public import UniqueCFT.Lattice.PlaneShellGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed radial level gives the same pair of separating surfaces
as the rectangular level. In each of four angular sectors, radius and
the smaller Cartesian coordinate control the other coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Entropy

/-- Horizontal observation of a space-time site. -/
def diskPoint (ω : Circle × ℂ) (i : Site) : ℂ := Sweep.position ω ![i 1, i 2]

def diskR (ω : Circle × ℂ) (R : ℝ) (i : Site) : ℝ := ‖diskPoint ω i‖ - R

theorem diskR_plane (ω : Circle × ℂ) (R : ℝ) (p : PlaneSite) :
    diskR ω R (planeEmbed p) = ‖Sweep.position ω p‖ - R := by
  rw [diskR, diskPoint, project_embed]

def disk (ω : Circle × ℂ) (R a : ℝ) (hR : 0 ≤ R) (ha : 8 ≤ a) : Geometry where
  L := 2 * R
  a := a
  level := diskR ω R
  length_nonneg := by linarith
  gap_large := ha
  lower i := by
    rw [diskR]
    linarith only [norm_nonneg (diskPoint ω i)]
  diff i j := by
    rw [diskR, diskR, sub_sub_sub_cancel_right]
    exact (abs_norm_sub_norm_le _ _).trans (norm_le_radius ω i j)
  reflect i := by simp [diskR, diskPoint, reflectSite_apply]

namespace Annulus

/-- In one sector of a thick annulus the absolute value of the larger
coordinate is controlled by radius and the smaller coordinate. -/
private theorem major_bound {u v p q r s h : ℝ}
    (hu : |p| ≤ u) (hv : |q| ≤ v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ^ 2 = u ^ 2 + p ^ 2) (hs' : s ^ 2 = v ^ 2 + q ^ 2)
    (hh : 0 ≤ h) (hR : |r - s| ≤ 8 * h) (hP : |p - q| ≤ 10 * h) :
    |u - v| ≤ 30 * h := by
  have hu' := (abs_nonneg _).trans hu
  have hv' := (abs_nonneg _).trans hv
  have h₁ : r ≤ 2 * u := by
    have hq := sq_le_sq₀ (abs_nonneg p) hu' |>.mpr hu
    rw [sq_abs] at hq
    nlinarith only [hr', hq, hr, hu', sq_nonneg u]
  have h₂ : s ≤ 2 * v := by
    have hq := sq_le_sq₀ (abs_nonneg q) hv' |>.mpr hv
    rw [sq_abs] at hq
    nlinarith only [hs', hq, hs, hv', sq_nonneg v]
  rcases (add_nonneg hu' hv').eq_or_lt with hz | hp
  · rw [abs_le]
    constructor <;> linarith
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = |(r - s) * (r + s) - (p - q) * (p + q)| := by
      rw [← abs_of_pos hp, ← abs_mul]
      congr 1
      nlinarith only [hr', hs']
    _ ≤ |r - s| * (r + s) + |p - q| * |p + q| := by
      simpa only [abs_mul, abs_of_nonneg (add_nonneg hr hs)] using
        abs_sub ((r - s) * (r + s)) ((p - q) * (p + q))
    _ ≤ (8 * h) * (2 * (u + v)) + (10 * h) * (u + v) :=
      add_le_add (mul_le_mul hR (by linarith only [h₁, h₂]) (add_nonneg hr hs)
        ((abs_nonneg _).trans hR))
        (mul_le_mul hP ((abs_add_le _ _).trans (add_le_add hu hv)) (abs_nonneg _)
          ((abs_nonneg _).trans hP))
    _ ≤ _ := by nlinarith only [mul_nonneg hh hp.le]

/-- Pick the horizontal or vertical axis as the larger coordinate. -/
def major (axis : Bool) (z : ℂ) : ℝ := if axis then z.re else z.im

def minor (axis : Bool) (z : ℂ) : ℝ := if axis then z.im else z.re

theorem norm_sq (axis : Bool) (z : ℂ) :
    ‖z‖ ^ 2 = |major axis z| ^ 2 + (minor axis z) ^ 2 := by
  rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
  cases axis <;> simp [major, minor] <;> ring

theorem sector_width {axis sign : Bool} {z w : ℂ} {h : ℝ}
    (hz : |minor axis z| ≤ |major axis z|) (hw : |minor axis w| ≤ |major axis w|)
    (hz' : if sign then 0 ≤ major axis z else major axis z ≤ 0)
    (hw' : if sign then 0 ≤ major axis w else major axis w ≤ 0)
    (hh : 0 ≤ h) (hr : |‖z‖ - ‖w‖| ≤ 8 * h) (hm : |minor axis z - minor axis w| ≤ 10 * h) :
    |z.re - w.re| ≤ 30 * h ∧ |z.im - w.im| ≤ 30 * h := by
  have ha := major_bound hz hw (norm_nonneg z) (norm_nonneg w) (norm_sq axis z)
    (norm_sq axis w) hh hr hm
  have hb : |major axis z - major axis w| ≤ 30 * h := by
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz' hw'
      rwa [abs_of_nonpos hz', abs_of_nonpos hw', neg_sub_neg, abs_sub_comm] at ha
    · simp only [↓reduceIte] at hz' hw'
      rwa [abs_of_nonneg hz', abs_of_nonneg hw'] at ha
  have hc := hm.trans (show 10 * h ≤ 30 * h by linarith)
  cases axis
  · exact ⟨hc, hb⟩
  · exact ⟨hb, hc⟩

end Annulus

end UniqueCFT.PlaneShell
end
