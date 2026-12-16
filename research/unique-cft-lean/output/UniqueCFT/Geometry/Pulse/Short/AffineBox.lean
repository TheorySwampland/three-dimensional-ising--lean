module

public import UniqueCFT.Geometry.Pulse.Short.AffineRemote

/-! The projection condition for a remote change places the entire
fixed box in the wedge, including for unbounded tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.AffineRemote

open Wedge Set

variable {w : ℝ} {g : Profile} (h : AffineRemote w g)

include h

theorem box_region : develop (box w) ⊆ region g := by
  have ht : develop (box w) ⊆ shiftRail 0 ⁻¹' region g := by
    apply develop_above (open_rectangle _ _ _) (fun _ hz => hz.2.1)
    intro z hz x
    by_cases he : g x = 0
    · rw [he]
      simp only [spacelike,plane,sub_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos hz.2.1 hz.2.1) (sq_nonneg _)
    have hu := closed_norm h.pos (subset_closure hz)
    exact h.project _ ((Complex.abs_re_le_norm z).trans hu)
      ((Complex.abs_im_le_norm z).trans hu) x he
  exact fun q hq => by simpa only [mem_preimage,shiftRail,sub_zero] using ht hq

theorem opposite_outside : opposite g ⊆ outside w := by
  rw [outside,develop_exterior]
  exact interior_maximal (fun _ hp _ hq => space_symm (spacelike_opposite (h.box_region hq) hp))
    (isOpen_opposite g)

end UniqueCFT.Geometry.Pulse.Short.AffineRemote
end
