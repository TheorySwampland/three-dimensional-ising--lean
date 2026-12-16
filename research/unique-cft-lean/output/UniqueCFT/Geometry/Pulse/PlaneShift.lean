module

public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Ring

/-! Translation of an arbitrary horizontal window and of its open
exterior in the preimage convention of translation covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

theorem position_add_plane (p : Point) (d : ℂ) :
    position (p + plane d) = position p + d := by
  apply Complex.ext
  · rfl
  · simp only [position,plane,Prod.fst_add,Prod.snd_add,Complex.add_im]
    ring

theorem time_add_plane (p : Point) (d : ℂ) : time (p + plane d) = time p := by
  simp only [time,plane,Prod.fst_add,Prod.snd_add]
  ring

theorem shifted_develop (d : ℂ) (A : Set ℂ) :
    shifted (plane d) (develop A) = develop ((fun z => z + d) ⁻¹' A) := by
  ext p
  change p + plane d ∈ develop A ↔ _
  simp only [mem_develop, time_add_plane, position_add_plane, mem_preimage,
    add_right_comm (position p) d]

theorem shifted_develop_exterior (d : ℂ) (A : Set ℂ) :
    shifted (plane d) (develop (closure A)ᶜ) =
      develop (closure ((fun z => z + d) ⁻¹' A))ᶜ := by
  rw [shifted_develop,preimage_compl]
  exact congrArg (fun U : Set ℂ => develop Uᶜ) ((Homeomorph.addRight d).preimage_closure A)

end UniqueCFT.Geometry.Pulse
end
