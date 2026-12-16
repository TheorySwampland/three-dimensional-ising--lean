module

public import UniqueCFT.Geometry.Pulse.NotchMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The closed projection of every changed point fits inside the
opening except at its bottom edge. Strict separation from the other
three sides is uniform across the selected perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.NotchBox

open Set Wedge

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}
    (o : NotchBox s) {x : ℝ} {z : ℂ}

theorem projection (hx : j.g x ≠ i.g x)
    (hz : ¬ spacelike (tilt s.positive w.c (plane z)) (0,x,j.g x)) :
    z.re ∈ Ioo o.start o.stop ∧ 0 ≤ z.im ∧ z.im < 2*(s.r*β) := by
  have hr := s.positive
  let b := s.r * (j.g x-w.c)
  have hp : 0 < b := mul_pos hr (sub_pos.mpr
    (by rw [← w.range_flat hx]; exact lt_of_le_of_ne (w.mono x) hx.symm))
  have hb : b ≤ s.r*β := mul_le_mul_of_nonneg_left
    (by rw [← w.range_flat hx]; linarith only [w.height x]) hr.le
  have he : z.im*(z.im - b) + (z.re-x)^2 ≤ 0 := by
    simp only [spacelike,tilt_apply,plane,sub_zero,not_lt] at hz
    have hh : s.r * z.im * (z.im/s.r+w.c-j.g x) = z.im*(z.im-b) := by
      unfold b
      field_simp
      ring
    rwa [hh] at hz
  have hlo : 0 ≤ z.im := le_of_not_gt fun h => by
    have hs := mul_pos_of_neg_of_neg h (sub_neg.mpr (h.trans hp))
    linarith only [hs,he,sq_nonneg (z.re-x)]
  have hhi : z.im ≤ b := le_of_not_gt fun h => by
    have hs := mul_pos (hp.trans h) (sub_pos.mpr h)
    linarith only [hs,he,sq_nonneg (z.re-x)]
  have ht : |z.re-x| ≤ b := by
    rw [← sq_le_sq₀ (abs_nonneg _) hp.le,sq_abs]
    linarith only [he,sq_nonneg (z.im-b/2),sq_nonneg b]
  exact ⟨o.horizontal hx (ht.trans hb),hlo,by linarith only [hp,hb,hhi]⟩

theorem projection_open (hx : j.g x ≠ i.g x)
    (hu : 0 < (tilt s.positive w.c (plane z)).1)
    (hz : ¬ spacelike (tilt s.positive w.c (plane z)) (0,x,j.g x)) :
    z ∈ o.opening := by
  have he := o.projection hx hz
  exact ⟨he.1,pos_of_mul_pos_right hu s.positive.le,he.2.2⟩

theorem projection_closed (hx : j.g x ≠ i.g x) :
    (0,x,j.g x) ∈ tilt s.positive w.c '' develop (closure o.opening) := by
  let f := tilt s.positive w.c
  refine ⟨f.symm (0,x,j.g x),?_,f.apply_symm_apply _⟩
  intro z hz
  have hu : ¬ spacelike (f (plane z)) (0,x,j.g x) := by
    intro h
    apply mem_shadow.mp hz
    rw [← tilt_spacelike s.positive w.c, Homeomorph.apply_symm_apply]
    exact space_symm h
  obtain ⟨hl,hm,hh⟩ := o.projection hx hu
  rw [o.closed_opening]
  exact ⟨Ioo_subset_Icc_self hl,hm,hh.le⟩

end UniqueCFT.Geometry.Pulse.NotchBox
end
