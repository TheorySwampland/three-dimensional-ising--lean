module

public import UniqueCFT.Entropy.Splice.Inward.Family
public import UniqueCFT.Entropy.Splice.Inward.Origin
public import UniqueCFT.Lattice.Loop.Splice.Inward.Inside
public import UniqueCFT.Lattice.Loop.Splice.Inward.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A small outward dilation from a point in the missing cap.
The transverse aperture and the distant cutoff increase faster
than the displacement of either local station. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor

structure Rise (p : Track) (x y k : ℝ) : Prop where
  pos : 0 < x
  lt : x < y
  upper : y ≤ p.ρ
  ratio : k = (p.r-x/256)/(p.r-y/256)

namespace Rise

variable {p : Track} {x y k : ℝ} (h : Rise p x y k)

def start := p.adjust x h.pos (h.lt.le.trans h.upper)
def finish := p.adjust y (h.pos.trans h.lt) h.upper

include h

theorem end_pos : 0 < y := h.pos.trans h.lt

theorem den : 0 < p.r-y/256 := by linarith only [h.upper,p.room,p.size]

theorem step : 1 < k := by
  rw [h.ratio,lt_div_iff₀ h.den]
  linarith only [h.lt]

theorem slack : 128*p.r*(k-1) < y-x := by
  have he := (eq_div_iff h.den.ne').mp h.ratio
  have ht : 0 < 128*p.r-y := by linarith only [h.upper,p.room,p.size]
  linarith only [he,mul_pos ht (sub_pos.mpr h.step)]

theorem small : k < 2 := by
  apply lt_of_mul_lt_mul_left _ p.rad.le
  linarith only [h.slack,h.pos,h.upper,p.room,p.size]

theorem room : k*x + 64*(k-1)*p.r < y := by
  have hx : x ≤ p.r := by linarith only [h.lt,h.upper,p.room,p.size]
  linarith only [h.slack,mul_le_mul_of_nonneg_left hx (sub_pos.mpr h.step).le,
    mul_pos p.rad (sub_pos.mpr h.step)]

theorem wide : k*x + 64*(k-1)*(p.b*p.r) < y := by
  have hw : p.b*p.r ≤ p.r := by linarith only [p.width,p.length]
  linarith only [h.room,mul_le_mul_of_nonneg_left hw (sub_pos.mpr h.step).le]

theorem margin : 0 < (k-1)*(p.b*p.r) :=
  mul_pos (sub_pos.mpr h.step) p.length

theorem long : k*h.start.L+3*p.r*(k-1) < h.finish.L := by
  have hr := p.rad
  have hL := p.outer_pos
  have hu : p.L*(1+x/p.r) ≤ 2*p.L := by
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hL.le
    linarith only [(div_le_one hr).mpr
      (show x ≤ p.r by linarith only [h.lt,h.upper,p.room,p.size])]
  have hs : 128*p.L*(k-1) < p.L*((y-x)/p.r) := by
    rw [← mul_div_assoc,lt_div_iff₀ hr]
    linarith only [mul_lt_mul_of_pos_left h.slack hL]
  rw [sub_div] at hs
  change k*(p.L*(1+x/p.r)) + 3*p.r*(k-1) < p.L*(1+y/p.r)
  linarith only [hs,mul_le_mul_of_nonneg_left hu (sub_pos.mpr h.step).le,
    mul_le_mul_of_nonneg_right p.outer (sub_pos.mpr h.step).le,mul_pos hL (sub_pos.mpr h.step)]

theorem floor {z : ℂ} (hz : p.r-x ≤ dist z (pole p.r)) :
    p.r-y < dist (lift p.r p.b k z) (pole p.r) := by
  have hp := zero_lt_one.trans h.step
  have he : k • (z-pole p.r) = lift p.r p.b k z - pole p.r +
      (k-1) • (origin p.r p.b-pole p.r) := by
    rw [lift,smul_sub,smul_sub,sub_smul,sub_smul,one_smul,one_smul]
    abel
  have hn := norm_add_le (lift p.r p.b k z - pole p.r) ((k-1) • (origin p.r p.b-pole p.r))
  rw [← he,norm_smul,norm_smul,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (sub_pos.mpr h.step).le,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hz hp.le,h.room,
    mul_le_mul_of_nonneg_left p.origin_distance (sub_pos.mpr h.step).le,
    mul_pos p.rad (sub_pos.mpr h.step)]

theorem upper_disk {z : ℂ} (hz : p.s ≤ dist z (-pole p.s)) :
    p.s < dist (lift p.r p.b k z) (-pole p.s) := by
  have hp := zero_lt_one.trans h.step
  have ha : dist (origin p.r p.b) (-pole p.s) < p.s := by
    rw [← sq_lt_sq₀ dist_nonneg (p.rad.trans_le p.upper).le,← sub_neg,upper_sq]
    simp only [origin]
    linarith only [mul_le_mul_of_nonneg_right p.width p.length.le,
      mul_le_mul_of_nonneg_right p.upper p.length.le,sq_pos_of_pos p.length]
  have he : k • (z- -pole p.s) = lift p.r p.b k z - -pole p.s +
      (k-1) • (origin p.r p.b- -pole p.s) := by
    rw [lift,smul_sub,smul_sub,sub_smul,sub_smul,one_smul,one_smul]
    abel
  have hn := norm_add_le (lift p.r p.b k z - -pole p.s) ((k-1) • (origin p.r p.b- -pole p.s))
  rw [← he,norm_smul,norm_smul,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (sub_pos.mpr h.step).le,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hz hp.le,
    mul_lt_mul_of_pos_left ha (sub_pos.mpr h.step)]

end Rise
end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
