module

public import UniqueCFT.Entropy.Inner.Far.Strip
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the two added disks the tilt of the corresponding supporting
line compensates for the extra height. On the outgoing side we keep
every support up to three eighths of the original parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}


namespace Column.Valid

variable {g : Column} (h : g.Valid)
include h

theorem tilt_range : tilt g.b ∈ Icc 0 (g.β/2) :=
  ⟨h.tilt_pos.le,by linarith only [h.aperture.1,h.tilt_le]⟩

theorem left_location (hp : p ≤ g.ρ) (hz : z ∈ g.bump r p false) :
    (align r p z).re < -(g.L/2) := by
  have hx := (abs_lt.mp (bump_coordinates hp hz).1).2
  simp only [anchor,Bool.false_eq_true,ite_false] at hx
  linarith only [hx,h.depth_le,h.far_end,h.order_end,h.scale]

theorem right_location (hp : p ≤ g.ρ) (hz : z ∈ g.bump r p true) :
    (align r p z).re ∈ Ioo 0 (11/10*g.L') := by
  have hx := abs_lt.mp (bump_coordinates hp hz).1
  simp only [anchor,ite_true] at hx
  constructor <;> linarith only [hx.1,hx.2,h.depth_le,h.far_end,h.scale]

theorem back_roof (hr : r ∈ Icc g.N (2*g.N)) (hp : p ∈ Icc 0 g.ρ)
    (hz : z ∈ g.top r p) (hx : (align r p z).re ≤ 0) (hy : 0 ≤ (align r p z).im) :
    (align r p z).im ≤ 2*r ∧ above (tilt g.b) (align r p z) < r := by
  rcases hz with (hz|hz)|hz
  · have ht := (shifted_iff h.half_range).mp hz
    have hh := ht 0 ⟨le_rfl,h.half_range.1.le⟩
    simp only [above,sin_zero,cos_zero,zero_mul,one_mul,zero_add] at hh
    exact ⟨by linarith only [hh,hr.1,h.scale],ht _ h.tilt_range⟩
  · have hh := (bump_coordinates hp.2 hz).2
    simp only [height,Bool.false_eq_true,ite_false] at hh
    have hs : tilt g.b/2 ≤ sin (tilt g.b) := by
      have hu : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
      have hu' := mul_le_mul_of_nonneg_right hu h.tilt_pos.le
      have ht := mul_le_sin h.tilt_pos.le
        (by linarith only [h.tilt_le,h.aperture.2,pi_gt_three] : tilt g.b ≤ π/2)
      linarith only [hu',ht]
    have hu := mul_le_mul hs (neg_le_neg (h.left_location hp.2 hz).le)
      (by linarith only [h.length_pos] : 0 ≤ - -(g.L/2))
      ((half_pos h.tilt_pos).le.trans hs)
    have hw := mul_le_of_le_one_left hy (cos_le_one (tilt g.b))
    have he : tilt g.b * g.L = 100*g.ρ := by rw [ρ]; ring
    unfold above
    constructor
    · linarith only [hh,h.depth_le,hp.1,hr.1,h.scale]
    linarith only [hh,hu,hw,he,h.depth_pos,hp.1]
  exact ((h.right_location hp.2 hz).1.not_ge hx).elim

theorem front_roof (hr : r ∈ Icc g.N (2*g.N)) (hp : p ∈ Icc 0 g.ρ)
    (hz : z ∈ g.top r p) (hx : 0 ≤ (align r p z).re) (hy : 0 ≤ (align r p z).im) :
    ∀ a ∈ Icc 0 (3*g.β/8), above a (align r p z) < r := by
  intro a ha
  rcases hz with (hz|hz)|hz
  · exact (shifted_iff h.half_range).mp hz a
      ⟨ha.1,by linarith only [ha.2,h.aperture.1]⟩
  · exact ((h.left_location hp.2 hz).not_ge (by linarith only [hx,h.length_pos])).elim
  have hh := (bump_coordinates hp.2 hz).2
  have hu := (mul_le_mul_of_nonneg_right ((sin_le ha.1).trans ha.2) hx).trans
    (mul_le_mul_of_nonneg_left (h.right_location hp.2 hz).2.le
      (by linarith only [h.aperture.1]))
  have hw := mul_le_of_le_one_left hy (cos_le_one a)
  unfold above
  linarith only [hh,hu,hw,h.depth_slope,h.depth_pos,hp.1,h.height_right hr]

end Column.Valid
end UniqueCFT.Entropy.Sweep.Inner.Far
end
