module

public import UniqueCFT.Entropy.Pulse.Removal
public import UniqueCFT.Entropy.WordSpatial

/-!
# A placement with fixed end disks

For intermediate shapes it suffices to rejoin the arms with a piece
containing the two disks. Take the relative commutant for the actual
segment. It agrees with the original piece at each endpoint by the
finite cut bound. No approximation of an intermediate tube is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι] {r : RailFamily Ω ι}

structure Station (Ω : H) where
  left : VonNeumannAlgebra H
  right : VonNeumannAlgebra H
  start : VonNeumannAlgebra H
  finish : VonNeumannAlgebra H
  arms : Apart left right
  left_test : (spatialGain Ω).test left
  right_test : (spatialGain Ω).test right
  initial : Cyclic start Ω
  first : Removable Ω start left
  last : Removable Ω finish right

namespace Station

variable (s : Station Ω)

def both := join s.left s.right

/-- A one-sided rejoining equality on each allowed deformation. -/
structure Rejoins (r : RailFamily Ω ι) : Prop where
  start : Apart s.start s.both
  cover : ∀ i, ∃ A, Apart A s.both ∧ s.start ≤ A ∧ s.finish ≤ A ∧ cap A s.both = r.outer i
  upper : ∀ i, (spatialGain Ω).test (r.upper i)
  lower : ∀ i, (spatialGain Ω).test (r.lower i)
  tails : (spatialGain Ω).test r.cap

namespace Rejoins

variable {s} (d : s.Rejoins r)

include d in
theorem whole (i : ι) : cap (cap (r.outer i) s.both) s.both = r.outer i := by
  obtain ⟨A,ha,_,_,he⟩ := d.cover i
  rw [← he]
  exact (closed_cap ha).cap_cap_eq

include d in
theorem ends (i : ι) :
    s.start ≤ cap (r.outer i) s.both ∧ s.finish ≤ cap (r.outer i) s.both := by
  obtain ⟨A,ha,hd,he,hq⟩ := d.cover i
  rw [← hq]
  exact ⟨hd.trans (le_cap_cap ha),he.trans (le_cap_cap ha)⟩

variable [TopologicalSpace.SeparableSpace H]

include d in
theorem fixed_test (v : Vacuum Ω) (side : Bool) (i : ι) :
    (spatialGain Ω).test (r.fixed side i) := by
  have e : s.start ≤ (r.fixed side i).commutant :=
    (d.ends i).1.trans (anti (((le_join_right _ _).trans_eq (r.outer_eq side i).symm).trans
      (le_join_left _ _)))
  cases side
  · exact spatial_test_join v.unit (d.upper i) d.tails (r.upper_cap i) (s.initial.mono e)
  · exact spatial_test_join v.unit (d.lower i) d.tails (r.lower_cap i) (s.initial.mono e)

def placement (d : s.Rejoins r) (v : Vacuum Ω) : Placement r where
  left := s.left
  right := s.right
  start := s.start
  finish := s.finish
  segment i := cap (r.outer i) s.both
  arms := s.arms
  left_test := s.left_test
  right_test := s.right_test
  arms_test := spatial_test_join v.unit s.left_test s.right_test s.arms (s.initial.mono d.start)
  fixed_test := d.fixed_test v
  start_le i := (d.ends i).1
  finish_le i := (d.ends i).2
  piece _ := rfl
  whole := d.whole

theorem segment_eq (d : s.Rejoins r) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) {i : ι} {A : VonNeumannAlgebra H}
    (ha : Apart A s.both) (hd : s.start ≤ A) (he : s.finish ≤ A)
    (hf : external Ω s.left s.start s.finish s.right A ≠ ⊤)
    (hc : cap A s.both = r.outer i) : (d.placement v).segment i = A :=
  (piece_of_external v hr s.first s.last hd he ha s.arms s.left_test s.right_test hf hc).symm

end Rejoins
end Station
end UniqueCFT.Entropy.PulseWord.Algebra
end
