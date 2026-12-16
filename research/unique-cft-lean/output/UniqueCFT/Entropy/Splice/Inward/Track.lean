module

public import UniqueCFT.Entropy.Splice.Inward.Place
public import UniqueCFT.Entropy.Splice.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A cut from the marked point to the disk normal of slope twice
the aperture. A horizontal cap closes it away from the support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward

open Anchor Set Metric

structure Track where
  r : ℝ
  b : ℝ
  s : ℝ
  d : ℝ
  L : ℝ
  ρ : ℝ
  δ : ℝ
  rad : 0 < r
  pos : 0 < b
  upper : r ≤ s
  narrow : 1024*curvature*b ≤ 1
  depth : 0 < d
  local_width : 16*d ≤ b*r
  outer : 4*r ≤ L
  gap : 0 < δ
  thin : 64*δ ≤ ρ
  tiny : 512*ρ ≤ d
  margin : 32*r*δ ≤ ρ^2

namespace Track
variable (p : Track)

theorem size : 0 < p.ρ := by linarith only [p.thin,p.gap]
theorem small : p.b ≤ 1/1024 := by
  have ht := p.narrow
  unfold curvature at ht
  linarith only [ht]
theorem width : 1024*(p.b*p.r) ≤ p.r := by
  linarith only [mul_le_mul_of_nonneg_right p.small p.rad.le]
theorem inside : 1024*p.ρ ≤ p.b*p.r := by linarith only [p.tiny,p.local_width,p.size]
theorem room : 1024*p.ρ ≤ p.r := by linarith only [p.inside,p.width,p.size]

def c := (Real.sqrt (1+(2*p.b)^2))⁻¹
def u := 2*p.b*p.c

theorem c_pos : 0 < p.c := by unfold c; positivity
theorem u_pos : 0 < p.u := mul_pos (mul_pos two_pos p.pos) p.c_pos
theorem unit : p.c^2 + p.u^2 = 1 := by
  have hh : 0 < 1+(2*p.b)^2 := by positivity
  unfold u c
  field_simp
  exact (Real.sq_sqrt (by positivity)).symm

theorem c_le : p.c ≤ 1 :=
  (sq_le_sq₀ p.c_pos.le zero_le_one).mp (by linarith only [p.unit,sq_nonneg p.u])

theorem u_le : p.u ≤ 2*p.b :=
  mul_le_of_le_one_right (mul_pos two_pos p.pos).le p.c_le

theorem c_ge : 99/100 ≤ p.c := by
  have hh := pow_le_pow_left₀ p.u_pos.le
    (p.u_le.trans (by linarith only [p.small] : 2*p.b ≤ 1/512)) 2
  exact (sq_le_sq₀ (by norm_num) p.c_pos.le).mp (by linarith only [p.unit,hh])

def axis : Circle := ⟨⟨p.c,p.u⟩,by
  change Complex.mk p.c p.u ∈ sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,
    Complex.normSq_apply]
  simpa only [sq,one_mul] using p.unit⟩

def place (z : ℂ) := rotation p.axis (z-pole p.r)
def across (z : ℂ) := -(p.place z).re
def high (z : ℂ) := (p.place z).im
def axisCut (z : ℂ) := min (min z.re (p.across z)) (p.b*p.r - |z.im|)

theorem place_isometry : Isometry p.place := by
  apply Isometry.of_dist_eq
  intro z w
  rw [place,place,(rotation _).isometry.dist_eq,dist_sub_right]

theorem place_norm (z : ℂ) : ‖p.place z‖ = dist z (pole p.r) := by
  rw [place,LinearIsometryEquiv.norm_map,dist_eq_norm]

theorem place_sq (z : ℂ) : p.across z ^2 + p.high z ^2 = dist z (pole p.r)^2 := by
  rw [← p.place_norm,Complex.sq_norm,Complex.normSq_apply,across,high,neg_sq,sq,sq]

theorem across_eq (z : ℂ) : p.across z = p.c*(2*p.b*(z.im+p.r)-z.re) := by
  rw [across,place,rotation_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  simp only [axis,pole,u]
  ring

theorem high_eq (z : ℂ) : p.high z = p.c*(z.im+p.r) + p.u*z.re := by
  rw [high,place,rotation_apply,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  simp only [axis,pole]
  ring

theorem across_lip (z w : ℂ) : |p.across z - p.across w| ≤ dist z w := by
  rw [across,across,neg_sub_neg,abs_sub_comm,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_eq
    ((dist_eq_norm _ _).symm.trans (p.place_isometry.dist_eq z w))

theorem high_lip (z w : ℂ) : |p.high z - p.high w| ≤ dist z w := by
  rw [high,high,← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans_eq
    ((dist_eq_norm _ _).symm.trans (p.place_isometry.dist_eq z w))

private theorem side (z w : ℂ) : p.axisCut z - p.axisCut w ≤ dist z w := by
  have hx : z.re-w.re ≤ dist z w := (le_abs_self _).trans (cross_lip false z w)
  have hy := (le_abs_self _).trans (p.across_lip z w)
  have hn : |w.im|-|z.im| ≤ dist z w := (le_abs_self _).trans
    ((abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (cross_lip true z w)))
  rw [sub_le_iff_le_add,axisCut,axisCut,add_min,add_min]
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (sub_le_iff_le_add.mp hx))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (sub_le_iff_le_add.mp hy))
  exact (min_le_right _ _).trans (by linarith only [hn])

theorem axis_lip (z w : ℂ) : |p.axisCut z - p.axisCut w| ≤ dist z w :=
  abs_sub_le_iff.mpr ⟨p.side z w,(p.side w z).trans_eq (dist_comm _ _)⟩

end Track
end UniqueCFT.Entropy.Sweep.Splice.Inward
end
