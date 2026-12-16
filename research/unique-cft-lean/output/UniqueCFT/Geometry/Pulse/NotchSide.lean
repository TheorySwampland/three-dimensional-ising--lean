module

public import UniqueCFT.Geometry.Pulse.NotchReal
import Mathlib.Tactic.Linarith

/-! The old seam is horizontal inside the opening. Its other side
remains strictly inside the old exterior even when a distant part of
the original profile lies below the local constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.NotchBox

open Set Wedge

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}
    (o : NotchBox s) {x : ℝ} {z : ℂ}

def collar : Set ℂ :=
  {z | z.re ∈ Ioo o.start o.stop ∧ z.im ∈ Ioo (-(2*(s.r*β))) (2*(s.r*β))}

theorem collar_open : IsOpen o.collar :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem collar_center (hx : j.g x ≠ i.g x) :
    (⟨x,0⟩ : ℂ) ∈ o.collar ∧
      tilt s.positive w.c (plane ⟨x,0⟩) = (0,x,i.g x) := by
  refine ⟨⟨o.horizontal hx ?_,neg_neg_of_pos o.heights.1,o.heights.1⟩,?_⟩
  · simp only [sub_self,abs_zero]
    exact (mul_pos s.positive w.positive).le
  · simp [tilt_apply,plane,w.range_flat hx]

theorem collar_below (hz : z ∈ o.collar) (hl : z.im < 0) :
    tilt s.positive w.c (plane z) ∈ i.upper := by
  have he : (⟨z.re,-z.im⟩ : ℂ) ∈ o.opening :=
    ⟨hz.1,neg_pos.mpr hl,neg_lt.mpr hz.2.1⟩
  have hu := mul_neg_of_pos_of_neg s.positive hl
  refine mem_opposite_of_spacelike i.g_cont i.g_out hu fun y => ?_
  have hv := o.upper_reflected (o.inside he) y
  simp only [spacelike,tilt_apply,plane,sub_zero,neg_div,mul_neg] at hv ⊢
  have hx : w.c - i.g y ≤ |i.g y-w.c| := by
    linarith only [neg_le_abs (i.g y-w.c)]
  linarith only [hv,mul_le_mul_of_nonpos_left hx hu.le]

theorem collar_split (hz : z ∈ o.collar) (hne : z.im ≠ 0) :
    tilt s.positive w.c (plane z) ∈ i.upper ∪ tilt s.positive w.c '' develop o.opening := by
  rcases lt_or_gt_of_ne hne with hl | hr
  · exact .inl (o.collar_below hz hl)
  · exact .inr (mem_image_of_mem _ (show z ∈ plane ⁻¹' develop o.opening by
      rw [plane_develop];exact ⟨hz.1,hr,hz.2.2⟩))

end UniqueCFT.Geometry.Pulse.NotchBox
end
