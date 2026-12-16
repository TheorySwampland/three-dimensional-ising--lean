module

public import UniqueCFT.Entropy.Pulse.Segment
public import UniqueCFT.Entropy.Pulse.ArmChannel
public import UniqueCFT.Entropy.Pulse.RailDisk
public import UniqueCFT.Geometry.Pulse.RailDiskTail

/-! The actual sweep lies inside the rail channel and is separated
from both planar tails. This gives one inclusion of the exterior
identity directly from locality. The reverse inclusion follows from
a rejoining identity and relative-commutant closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {R h τ k a L : ℝ} {w : Path}

/-- The capped exterior. Its three pieces all use the rail frame. -/
def exterior (N : Net H) (f : Rails a L) :=
  join (N.alg f.upper) (join (N.alg f.lower) (N.alg (tails a L)))

theorem apart_exterior {A : VonNeumannAlgebra H} (hl : Local N.alg) {f : Rails a L}
    (hi : A ≤ N.alg f.channel) (ht : Apart A (N.alg (tails a L))) :
    Apart A (exterior N f) := by
  have hu : Apart (N.alg f.channel) (N.alg f.upper) :=
    hl _ _ f.open_upper f.open_channel fun _ hp _ hq => Rails.upper_channel hp hq
  have hd : Apart (N.alg f.channel) (N.alg f.lower) :=
    hl _ _ f.open_lower f.open_channel fun _ hp _ hq => Rails.lower_channel hp hq
  exact (hu.mono hi le_rfl).join_right ((hd.mono hi le_rfl).join_right ht)

/-- Express a commutant equality in the form needed by the algebraic
transport argument. -/
theorem exterior_eq_of_rejoin {A : VonNeumannAlgebra H} {f : Rails a L}
    (hr : join A (join (N.alg f.lower) (N.alg (tails a L))) = (N.alg f.upper).commutant)
    (hc : ClosedOver A (join (N.alg f.lower) (N.alg (tails a L)))) :
    A.commutant = exterior N f := by
  have he := Gain.recover hc hr
  rw [he, Algebra.cap, VonNeumannAlgebra.commutant_commutant]
  rfl

namespace Speed

variable (s : Speed R h τ k)

theorem whole_channel (N : Net H) (hw : Path.Straight w) :
    wholeTube N R h τ k w ≤ N.alg (s.rails hw).channel :=
  join_le.mpr ⟨N.mono (s.initial_disk hw), N.mono (s.arm_channel hw)⟩

include s in
theorem whole_tails (hl : Local N.alg) (hw : Path.Straight w) :
    Apart (wholeTube N R h τ k w) (N.alg (tails (2*R) (duration h w))) := by
  apply Apart.join_left
  · apply Apart.symm
    apply hl _ _ (isOpen_railFrame _ (isOpen_disk _)) (open_tails _ _)
    rintro _ ⟨p,hp,rfl⟩ _ hq
    exact spacelike_disk_tails (duration_nonneg s.step.le w) hp hq
  · apply Apart.symm
    apply hl _ _ (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _)) (open_tails _ _)
    rintro _ ⟨p,hp,rfl⟩ _ hq
    exact s.spacelike_arm_tails hw hp hq

theorem whole_apart (hl : Local N.alg) (hw : Path.Straight w) :
    Apart (wholeTube N R h τ k w) (exterior N (s.rails hw)) :=
  apart_exterior hl (s.whole_channel N hw) (s.whole_tails hl hw)

theorem outer_le (hl : Local N.alg) (hw : Path.Straight w) :
    exterior N (s.rails hw) ≤ (wholeTube N R h τ k w).commutant :=
  (s.whole_apart hl hw).symm

/-- The interior and exterior joins are the remaining open-slice
statements. Wedge duality supplies the exact half-space commutant. -/
theorem whole_eq (hw : Path.Straight w)
    (h₁ : join (wholeTube N R h τ k w) (N.alg (tails (2*R) (duration h w))) =
      N.alg (s.rails hw).channel)
    (h₂ : join (N.alg (s.rails hw).channel) (N.alg (s.rails hw).lower) =
      (N.alg (s.rails hw).upper).commutant)
    (hc : ClosedOver (wholeTube N R h τ k w)
      (join (N.alg (s.rails hw).lower) (N.alg (tails (2*R) (duration h w))))) :
    (wholeTube N R h τ k w).commutant = exterior N (s.rails hw) := by
  refine exterior_eq_of_rejoin ?_ hc
  rw [join_comm (N.alg (s.rails hw).lower), ← join_assoc, h₁, h₂]

end Speed
end UniqueCFT.Entropy.Pulse
end
