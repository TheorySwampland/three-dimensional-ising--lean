module

public import UniqueCFT.Geometry.Pulse.RemoteBox
public import UniqueCFT.Geometry.Pulse.RailDual
public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Entropy.Pulse.TiltMotion
public import UniqueCFT.Entropy.Pulse.SeamAnnulus

/-!
# Truncated lower wedge in a translated rectangle

The flat part of the seam is removable outside a large disk. Propagation
from the translated plane then places the whole truncated relative
commutant in the dual of a bounded positive-side rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set Metric PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {a L : ℝ}

theorem truncateRail_localized (C : CutData S)
    (hp : Propagates S.net) (hh : HorizontalRemoval S.net) (s : Rails a L) (n : ℕ) :
    ∃ x y ℓ t c : ℝ, 0 < y ∧ 0 < ℓ ∧ 0 < t ∧
      truncateRail (S.net.alg s.lower) (S.net.alg (remote a n)) ≤
        (S.net.alg (tilt one_pos c '' develop (closure (lineBox x y ℓ t))ᶜ)).commutant := by
  obtain ⟨R,hR,hfar⟩ := s.far_horizontal n
  obtain ⟨x,y,ℓ,t,c,hy,hℓ,ht,hbox⟩ := s.remote_box hR
  have ho : IsOpen s.lowerInterior :=
    (isOpen_opposite _).preimage (continuous_shiftRail _)
  have he : IsOpen (closedBall (0 : ℂ) R)ᶜ := isClosed_closedBall.isOpen_compl
  have hd : S.net.alg (develop (closedBall (0 : ℂ) R)ᶜ) ≤
      join (S.net.alg s.lowerInterior) (S.net.alg (remote a n)) := by
    apply hh a _ _ he
    intro z hz hn
    have hr : R ≤ ‖z‖ := by
      rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at hz
      exact hz.le
    rcases hfar z hr hn with h | h
    · exact ⟨_,ho,h,le_join_left _ _⟩
    exact ⟨_,open_remote _ _,h,le_join_right _ _⟩
  refine ⟨x,y,ℓ,t,c,hy,hℓ,ht,?_⟩
  rw [truncateRail_eq,s.lower_dual C]
  apply anti
  apply (tilt_pushes S one_pos c).from_plane hp isClosed_closure.isOpen_compl
  intro z hz
  rcases hbox z hz with h | h
  · exact ⟨_,ho,h,le_join_left _ _⟩
  exact ⟨_,isOpen_develop he,h,hd⟩

end UniqueCFT.Entropy.Pulse
end
