module

public import UniqueCFT.Entropy.Splice.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two stations of the transverse cut are the upper and the
rightmost points of the original disk. At each station the positive
side of the cut becomes a left arm in a rigid frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric

structure Aperture (g : Bend) (r b L ρ δ : ℝ) : Prop extends Guard g r b where
  outer : 4*r ≤ L
  positive : 0 < δ
  thin : 32*δ ≤ ρ
  small_pad : 1024*ρ ≤ g.d
  margin : 8*g.T*δ ≤ ρ^2

variable {g : Bend} {r b L ρ δ : ℝ} {z w : ℂ} {j : Bool}

def line (r : ℝ) (z : ℂ) := min (min z.re z.im) (2*r - ‖z‖)
def cross (j : Bool) (z : ℂ) := if j then z.im else z.re
def along (j : Bool) (z : ℂ) := if j then z.re else z.im

def station (r ρ : ℝ) (j : Bool) : ℂ := if j then ⟨r-ρ,0⟩ else ⟨0,r-ρ⟩
def pad (r ρ : ℝ) (j : Bool) := ball (station r ρ j) ρ
def pair (r ρ : ℝ) := pad r ρ false ∪ pad r ρ true
def seam (r ρ : ℝ) := sphere (station r ρ false) ρ ∪ sphere (station r ρ true) ρ

def twist (j : Bool) : Circle := if j then ⟨Complex.I,by
  change Complex.I ∈ sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm,Complex.norm_I]⟩ else -1

def mark (r ρ : ℝ) (j : Bool) := rotation (twist j) (station r ρ j)
def go (r ρ : ℝ) (j : Bool) := Curve.frame (twist j) (mark r ρ j)
def arm (r ρ : ℝ) (i j : Bool) := go r ρ j ⁻¹'
  (if i then rightArm ρ (3*ρ) else leftArm ρ (3*ρ))

theorem go_norm (r ρ : ℝ) (j : Bool) (z : ℂ) :
    ‖go r ρ j z‖ = dist z (station r ρ j) := by
  rw [go,Curve.frame,mark,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]

theorem go_disk (r ρ : ℝ) (j : Bool) : go r ρ j ⁻¹' ball 0 ρ = pad r ρ j := by
  ext z
  rw [mem_preimage,mem_ball,dist_zero_right,go_norm]
  rfl

theorem go_re (r ρ : ℝ) (j : Bool) (z : ℂ) : (go r ρ j z).re = -cross j z := by
  rw [go,Curve.frame,mark,← map_sub,rotation_apply]
  cases j <;> simp [twist,station,cross]

theorem go_im (r ρ : ℝ) (j : Bool) (z : ℂ) :
    |(go r ρ j z).im| = |along j z - (r-ρ)| := by
  rw [go,Curve.frame,mark,← map_sub,rotation_apply]
  cases j <;> simp [twist,station,along]
  exact abs_sub_comm _ _

theorem components (j : Bool) (z : ℂ) :
    cross j z ^ 2 + along j z ^ 2 = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp [cross,along,pow_two,add_comm]

theorem at_axis (ht : cross j z = 0) (ha : |along j z - (r-ρ)| < ρ) : z ∈ pad r ρ j := by
  change dist z (station r ρ j) < ρ
  rw [← go_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rwa [go_re,ht,neg_zero,abs_zero,zero_add,go_im]

theorem cross_lip (j : Bool) (z w : ℂ) : |cross j z - cross j w| ≤ dist z w := by
  rw [dist_eq_norm]
  cases j
  · simpa [cross] using Complex.abs_re_le_norm (z-w)
  simpa [cross] using Complex.abs_im_le_norm (z-w)

theorem along_lip (j : Bool) (z w : ℂ) : |along j z - along j w| ≤ dist z w :=
  by cases j <;> [exact cross_lip true z w; exact cross_lip false z w]

private theorem line_side (r : ℝ) (z w : ℂ) : line r z - line r w ≤ dist z w := by
  have hx := (le_abs_self _).trans (cross_lip false z w)
  have hy := (le_abs_self _).trans (cross_lip true z w)
  have hn := norm_sub_norm_le w z
  rw [← dist_eq_norm,dist_comm] at hn
  change z.re - w.re ≤ _ at hx
  change z.im - w.im ≤ _ at hy
  rw [sub_le_iff_le_add,line,line,add_min,add_min]
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (sub_le_iff_le_add.mp hx))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (sub_le_iff_le_add.mp hy))
  exact (min_le_right _ _).trans (by linarith only [hn])

theorem line_lip (r : ℝ) (z w : ℂ) : |line r z - line r w| ≤ dist z w :=
  abs_sub_le_iff.mpr ⟨line_side r z w,(line_side r w z).trans_eq (dist_comm _ _)⟩

namespace Aperture
variable (h : Aperture g r b L ρ δ)
include h

theorem radius : 0 < ρ := by linarith only [h.positive,h.thin]
theorem span : 1024*ρ ≤ r := by linarith only [h.small_pad,h.thickness,g.radius]
theorem station_norm (j : Bool) : ‖station r ρ j‖ = r-ρ := by
  have hp : 0 ≤ r-ρ := by linarith only [h.radius,h.span]
  apply (sq_eq_sq₀ (norm_nonneg _) hp).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp [station,pow_two]

theorem line_center (j : Bool) : line r (station r ρ j) = 0 := by
  have hx : 0 ≤ r-ρ := by linarith only [h.radius,h.span]
  have hy : 0 ≤ 2*r-(r-ρ) := by linarith only [h.radius,h.span]
  rw [line,h.station_norm]
  cases j <;> simp [station,min_eq_left hx,min_eq_right hx,min_eq_left hy]

theorem pad_line (hz : z ∈ pad r ρ j) : |line r z| < ρ := by
  have he := (line_lip r z (station r ρ j)).trans_lt (show dist z (station r ρ j) < ρ from hz)
  rwa [h.line_center,sub_zero] at he

theorem pad_ball (hz : z ∈ pad r ρ j) : z ∈ ball (0:ℂ) r := by
  have ht := dist_triangle z (station r ρ j) 0
  rw [dist_zero_right (a := station r ρ j),h.station_norm] at ht
  exact ht.trans_lt (by linarith only [show dist z (station r ρ j) < ρ from hz])

end Aperture
end UniqueCFT.Entropy.Sweep.Splice
end
