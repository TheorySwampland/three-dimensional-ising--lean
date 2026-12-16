module

public import UniqueCFT.Entropy.Pulse.RailProfile
public import UniqueCFT.Geometry.Pulse.RailDisk

/-! Each straight path includes both stationary disks in its channel.
The two statements also apply to the path of length zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {w : Path}

theorem initial_disk (hw : Path.Straight w) :
    railFrame R '' disk R ⊆ (s.rails hw).channel := by
  have hh := (s.rails hw).diskAt_subset (s.profile_gap w) (e := 0) (by simp)
  simpa only [show move 0 0 0 = id from funext move_zero, image_id] using hh

theorem terminal_disk (hw : Path.Straight w) :
    railFrame R '' (move (duration h w) 0 0 '' disk R) ⊆ (s.rails hw).channel :=
  (s.rails hw).diskAt_subset (s.profile_gap w) (e := duration h w) (by simp)

end UniqueCFT.Entropy.Pulse.Speed
end
