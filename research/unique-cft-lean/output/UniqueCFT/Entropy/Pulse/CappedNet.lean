module

public import UniqueCFT.Geometry.Pulse.Capped
public import UniqueCFT.Entropy.Pulse.RailJoin
public import UniqueCFT.Entropy.Pulse.RailSchedule
public import UniqueCFT.Entropy.Pulse.Terrace

/-! Open-slice gluing for a channel with two fixed caps. The stationary
side includes the planar tails. Nonemptiness and the interior reserves
give the cyclicity and matrix hypotheses for its transport law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : Wedge.System H} {Ω : H} {R a L : ℝ} {i j : Rails a L}

/-- The three gluing inequalities, without any commutant equalities. -/
structure CapSeams (N : Net H) (a L : ℝ) : Prop where
  tails : ∀ i : Rails a L, i.Guarded →
    N.alg i.channel ≤ N.alg (i.capped ∪ Geometry.Pulse.tails a L)
  upper : ∀ i : Rails a L, i.Guarded →
    N.alg i.lowerInterior ≤ N.alg (i.channel ∪ i.upper)
  lower : ∀ i : Rails a L, i.Guarded →
    N.alg (region i.g) ≤ N.alg (i.channel ∪ i.lower)

namespace Capped

def moving (N : Net H) (i : Rails a L) (side : Bool) :=
  if side then N.alg i.upper else N.alg i.lower

def fixed (N : Net H) (i : Rails a L) (side : Bool) :=
  join (moving N i (!side)) (N.alg (tails a L))

theorem split (N : Net H) (i : Rails a L) (side : Bool) :
    exterior N i = join (moving N i side) (fixed N i side) := by
  cases side
  · change join (N.alg i.upper) (join (N.alg i.lower) _) = join (N.alg i.lower) (join (N.alg i.upper) _)
    rw [← join_assoc, join_comm (N.alg i.upper) (N.alg i.lower), join_assoc]
  · rfl

theorem moving_mono (N : Net H) (side : Bool) (h : i ≤ j) :
    moving N i side ≤ moving N j side := by
  cases side
  · exact N.mono (Rails.lower_mono h)
  · exact N.mono (Rails.upper_mono h)

theorem apart (hl : Local N.alg) (i : Rails a L) (side : Bool) :
    Apart (N.alg i.capped) (fixed N i side) := by
  have ht : Apart (N.alg i.capped) (N.alg (tails a L)) :=
    Apart.symm (hl _ _ i.open_capped (open_tails _ _)
      (fun _ hp _ hq => Rails.capped_tails hp hq))
  have h := apart_exterior hl (N.mono (show i.capped ⊆ i.channel from inter_subset_left)) ht
  rw [split N i side] at h
  exact h.mono le_rfl (le_join_right _ _)

theorem rail_apart (hl : Local N.alg) (i : Rails a L) (side : Bool) :
    Apart (moving N i side) (fixed N i side) := by
  have hu : Apart (N.alg i.upper) (N.alg i.lower) :=
    hl _ _ i.open_lower i.open_upper (fun _ hp _ hq => space_symm (Rails.apart hq hp))
  cases side
  · exact hu.symm.join_right (Apart.symm (hl _ _ i.open_lower (open_tails _ _)
      (fun _ hp _ hq => Rails.lower_tails hp hq)))
  · exact hu.join_right (Apart.symm (hl _ _ i.open_upper (open_tails _ _)
      (fun _ hp _ hq => Rails.upper_tails hp hq)))

theorem rejoin (D : CutData S) (h : CapSeams S.net a L) (hi : i.Guarded) (side : Bool) :
    join (S.net.alg i.capped) (fixed S.net i side) = (moving S.net i side).commutant := by
  have he : join (S.net.alg i.capped) (S.net.alg (tails a L)) = S.net.alg i.channel := by
    rw [← alg_union _ i.open_capped (open_tails _ _)]
    exact le_antisymm (S.net.mono (union_subset inter_subset_left i.tails_inside)) (h.tails i hi)
  rw [fixed,join_comm (moving _ _ _),← join_assoc,he]
  cases side
  · exact (rejoin_upper D i (h.upper i hi)).2
  · exact (rejoin_lower D i (h.lower i hi)).2

variable (d : RailSchedule N Ω R) {s t : Rails (2*R) L}

include d in
theorem cyclic (i : Rails (2*R) L) (side : Bool) :
    Cyclic (fixed N i side) Ω :=
  (d.cyclic _ (open_tails _ _) (tails_reserve i.pos L).nonempty).mono (le_join_right _ _)

include d in
theorem test [TopologicalSpace.SeparableSpace H] (v : Vacuum Ω) (hs : s.Guarded) (side : Bool) :
    (spatialGain Ω).test (fixed N s side) := by
  have h := (d.cyclic _ s.open_capped hs.capped_nonempty).mono (apart d.local_net s side)
  let i : Rails.GuardedPair (2*R) L := ⟨s,hs⟩
  have ht := (d.tests L).tails_test d.local_net d.cyclic i
  cases side
  · exact spatial_test_join v.unit ((d.tests L).upper_test d.local_net d.cyclic i)
      ht (((d.tests L).data d.local_net).upper_cap i) h
  · exact spatial_test_join v.unit ((d.tests L).lower_test d.local_net d.cyclic i)
      ht (((d.tests L).data d.local_net).lower_cap i) h

end Capped
end UniqueCFT.Entropy.Pulse
end
