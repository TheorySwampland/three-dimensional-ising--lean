module

public import UniqueCFT.Entropy.Splice.Bent.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transport of the two cones. The Möbius image of the whole
lower half-plane is inside the fixed circular cap. This permits
the use of one comparison host for every angle in a band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart
open Geometry.RepairArc Geometry.RepairRadius

variable {g g₀ : Bend} {z : ℂ} {r b : ℝ}

namespace Bent

private theorem transfer (hr : 0 < r) (hd : divisor z ≠ 0)
    (hh : 0 < height r (z-pole r))
    (hk : height r (z-pole r) < curvature*gap r (z-pole r)) :
    0 < height (small r) (bend z-pole (small r)) ∧
      height (small r) (bend z-pole (small r)) <
        curvature * gap (small r) (bend z-pole (small r)) := by
  have ht := right_height hr hd
  have hh' : 0 < height (small r) (bend z-pole (small r)) * weight z := by
    rw [← mul_lt_mul_iff_left₀ (show 0 < 1+2*r/3 by positivity),zero_mul,ht]
    exact hh
  refine ⟨pos_of_mul_pos_left hh' (weight_pos hd).le,?_⟩
  rw [← mul_lt_mul_iff_left₀ (weight_pos hd),gap_eq,mul_assoc,square hd]
  rw [gap_eq] at hk
  exact lt_of_le_of_lt (le_mul_of_one_le_right hh'.le
    (show 1 ≤ 1+2*r/3 by linarith only [hr])) (ht.trans_lt hk)

private theorem angle (hr : 0 < r) (hd : divisor z ≠ 0) (b : ℝ) :
    bentWidth r b * (2*small r*(bend z).re) * weight z = b * (2*r*z.re) := by
  calc
    _ = 2*(bentWidth r b * small r) * ((bend z).re * weight z) := by ring
    _ = _ := by rw [width hr b,real hd]; ring

theorem stream_transfer (hr : 0 < r) (hd : divisor z ≠ 0) (hz : z ∈ stream r b) :
    bend z ∈ stream (small r) (bentWidth r b) := by
  obtain ⟨hh,hk⟩ := transfer hr hd hz.1 hz.2.1
  refine ⟨hh,hk,?_⟩
  have ht := hz.2.2
  rw [gap_eq] at ht ⊢
  simp only [Complex.sub_re,pole,sub_zero] at ht ⊢
  rw [← mul_lt_mul_iff_left₀ (weight_pos hd),mul_assoc,square hd,angle hr hd]
  exact ht

theorem wake_transfer (hr : 0 < r) (hd : divisor z ≠ 0) (hz : z ∈ wake r b) :
    bend z ∈ wake (small r) (bentWidth r b) := by
  obtain ⟨hh,hk⟩ := transfer hr hd hz.1 hz.2.1
  refine ⟨hh,hk,?_⟩
  have ht := hz.2.2
  rw [gap_eq] at ht ⊢
  rw [← mul_lt_mul_iff_left₀ (weight_pos hd),mul_assoc,angle hr hd,square hd]
  exact ht

theorem left (hd : divisor z ≠ 0) (hx : z.re < 0) :
    (bend z - pole r).re < 0 := by
  simp only [Complex.sub_re,pole,sub_zero]
  rwa [← mul_lt_mul_iff_left₀ (weight_pos hd),zero_mul,real hd]

theorem deep_cap (hT : 4 ≤ g₀.T) (hd : divisor z ≠ 0)
    (hq : 0 < ‖z‖^2) (hy : z.im ≤ ‖z‖^2/6) :
    (bend z).im < 0 ∧ bend z - pole r ∈ cap r g₀.T := by
  have hi : (bend z).im < 0 := by
    rw [← mul_lt_mul_iff_left₀ (weight_pos hd),zero_mul,imag hd]
    linarith only [hq,hy]
  refine ⟨hi,translated_cap.mpr ?_⟩
  rw [← sq_lt_sq₀ dist_nonneg g₀.total.le,← sub_neg,dist_eq_norm,
    ← height_norm,height_eq,← mul_lt_mul_iff_left₀ (weight_pos hd),
    zero_mul,add_mul,square hd,mul_assoc (2*g₀.T),imag hd]
  linarith only [hq,hy,mul_le_mul_of_nonpos_right hT
    (show z.im - ‖z‖^2/3 ≤ 0 by linarith only [hy,hq])]

theorem cap_below (hT : 4 ≤ g₀.T) (hy : z.im < 0) :
    (bend z).im < 0 ∧ bend z - pole r ∈ cap r g₀.T :=
  deep_cap hT (regular hy) (sq_pos_of_pos (norm_pos_iff.mpr
    (show z ≠ 0 from fun he => by simp [he] at hy)))
    (hy.le.trans (by positivity))

theorem ahead_below (hT : 4 ≤ g₀.T) (hr : 0 < r) (hy : z.im < 0)
    (hz : z ∈ stream r b) : bend z ∈ ahead g₀ (small r) (bentWidth r b) := by
  have hh := cap_below (r := small r) hT hy
  refine ⟨stream_transfer hr (regular hy) hz,?_,Or.inr hh.2⟩
  simp only [Complex.sub_im,pole]
  linarith only [hh.1]

end Bent

theorem Guard.bent_active (h : Guard g r b) (hT : 4 ≤ g₀.T) :
    bend '' g.active ⊆ ahead g₀ (Geometry.RepairRadius.small r) (bentWidth r b) ∪ sphere (pole (Geometry.RepairRadius.small r)) (Geometry.RepairRadius.small r) := by
  rintro _ ⟨z,hz,rfl⟩
  exact (h.active hz).imp (Bent.ahead_below hT h.reserve.pos hz.1.2.2)
    (Bent.sphere h.reserve.pos)

theorem Guard.bent_plate (h : Guard g r b) (hT : 4 ≤ g₀.T) :
    bend '' g.filled r ⊆ ahead g₀ (Geometry.RepairRadius.small r) (bentWidth r b) ∪
      behind g₀ (Geometry.RepairRadius.small r) (bentWidth r b) ∪ ball (pole (Geometry.RepairRadius.small r)) (Geometry.RepairRadius.small r) ∪
        sphere (pole (Geometry.RepairRadius.small r)) (Geometry.RepairRadius.small r) := by
  rintro _ ⟨z,hz,rfl⟩
  have hy := Bent.below_filled g r z hz
  have hd := Bent.regular hy
  rcases lt_trichotomy (dist z (pole r)) r with ht|ht|ht
  · exact Or.inl (Or.inr ((Bent.disk_iff h.reserve.pos hd).mpr ht))
  · exact Or.inr (Bent.sphere h.reserve.pos ht)
  have hp := hz.resolve_right (not_lt_of_ge ht.le)
  apply Or.inl
  apply Or.inl
  rcases lt_or_ge 0 z.re with hx|hx
  · exact Or.inl (Bent.ahead_below hT h.reserve.pos hy (h.front_box hp.1 hx ht))
  have hx' : z.re < 0 := hx.lt_of_ne fun he => by
    have hu := above h.reserve.pos ht
    rw [shifted_height,he] at hu
    linarith only [hu,mul_neg_of_pos_of_neg
      (show 0 < z.im+2*r by linarith only [hp.1.2.2.1,h.thickness,g.radius]) hy]
  exact Or.inr ⟨Bent.wake_transfer h.reserve.pos hd (h.back_box hp.1 hx ht),
    Or.inr (Or.inl ⟨Bent.left hd hx',(Bent.cap_below hT hy).2⟩)⟩

end UniqueCFT.Entropy.Sweep.Splice
end
