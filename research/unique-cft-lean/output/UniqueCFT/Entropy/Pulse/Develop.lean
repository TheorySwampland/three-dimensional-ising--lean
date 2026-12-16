module

public import UniqueCFT.Geometry.Pulse.DevelopPlane
public import UniqueCFT.Entropy.Pulse.Plane

/-!
The three windows of a straight horizontal cut and their spacetime
developments, at any position of the disk center.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Sweep Metric Set


theorem develop_ball (R : ℝ) : develop (ball (0 : ℂ) R) = disk R := by
  rw [← plane_disk, develop_disk]

theorem develop_leftArm (R L : ℝ) : develop (leftArm R L) = arm R L false 0 0 := by
  rw [← plane_leftArm, develop_arm]

theorem develop_rightArm (R L : ℝ) : develop (rightArm R L) = arm R L true 0 0 := by
  rw [← plane_rightArm, develop_arm]

theorem develop_move_section (T : Set Point) (x : ℝ) :
    develop (plane ⁻¹' (move x 0 0 '' T)) = move x 0 0 '' develop (plane ⁻¹' T) := by
  rw [← develop_move]
  congr 1
  ext z
  exact plane_mem_move x T

theorem develop_diskAt (R x : ℝ) : develop (diskAt R x) = move x 0 0 '' disk R := by
  rw [← plane_diskAt, develop_move_section, develop_disk]

theorem develop_leftAt (R x L : ℝ) :
    develop (leftAt R x L) = move x 0 0 '' arm R L false 0 0 := by
  rw [← plane_leftAt, develop_move_section, develop_arm]

theorem develop_rightAt (R x L : ℝ) :
    develop (rightAt R x L) = move x 0 0 '' arm R L true 0 0 := by
  rw [← plane_rightAt, develop_move_section, develop_arm]


end UniqueCFT.Entropy.Pulse
end
