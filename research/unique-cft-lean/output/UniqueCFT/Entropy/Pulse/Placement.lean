module

public import UniqueCFT.Entropy.Pulse.Signed
public import UniqueCFT.Entropy.WordInsert

/-!
# Segment placements with fixed end disks and exterior arms

A placement keeps the two arms and the disks fixed while both rails
vary. Either rail can become the moving wedge. The exact exterior of
the segment supplies all commutations with the fixed arms.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι]

namespace RailFamily

variable (r : RailFamily Ω ι) {i j : ι}

/-- The selected rail. The other rail and the cap form the fixed test. -/
def moving (side : Bool) (i : ι) := if side then r.upper i else r.lower i

def fixed (side : Bool) (i : ι) := join (r.moving (!side) i) r.cap

def outer (i : ι) := join (r.upper i) (join (r.lower i) r.cap)

theorem moving_mono (side : Bool) : Monotone (r.moving side) := by
  cases side
  · exact r.lower_mono
  · exact r.upper_mono

theorem outer_mono : Monotone r.outer :=
  fun _ _ hij => join_mono (r.upper_mono hij) (join_mono (r.lower_mono hij) le_rfl)

theorem outer_eq (side : Bool) (i : ι) : r.outer i = join (r.moving side i) (r.fixed side i) := by
  cases side
  · change join _ (join (r.lower i) r.cap) = join (r.lower i) (join (r.upper i) r.cap)
    rw [← join_assoc, join_comm (r.upper i) (r.lower i), join_assoc]
  · rfl

theorem moving_apart (side : Bool) (i : ι) : Apart (r.moving side i) (r.fixed side i) := by
  cases side
  · exact (r.apart i).symm.join_right (r.lower_cap i)
  · exact (r.apart i).join_right (r.upper_cap i)

theorem signed_move (v : Vacuum Ω) (flat : ι) (side : Bool)
    (hij : i ≤ j) (he : r.moving (!side) i = r.moving (!side) j) :
    r.signed flat j = r.signed flat i +
      (chargeAt Ω (r.moving side i) (r.moving side j) (r.fixed side i)).toReal := by
  cases side
  · exact r.signed_lower v flat hij he
  · exact r.signed_upper v flat hij he

end RailFamily

/-- The two external merge costs, with no conversion to real values. -/
def external (Ω : H) (L D E R A : VonNeumannAlgebra H) :=
  chargeAt Ω D A L + chargeAt Ω E (join A L) R

structure Placement (r : RailFamily Ω ι) where
  left : VonNeumannAlgebra H
  right : VonNeumannAlgebra H
  start : VonNeumannAlgebra H
  finish : VonNeumannAlgebra H
  segment : ι → VonNeumannAlgebra H
  arms : Apart left right
  left_test : (spatialGain Ω).test left
  right_test : (spatialGain Ω).test right
  arms_test : (spatialGain Ω).test (join left right)
  fixed_test : ∀ side i, (spatialGain Ω).test (r.fixed side i)
  start_le : ∀ i, start ≤ segment i
  finish_le : ∀ i, finish ≤ segment i
  piece : ∀ i, segment i = cap (r.outer i) (join left right)
  whole : ∀ i, cap (segment i) (join left right) = r.outer i

namespace Placement

variable {r : RailFamily Ω ι} (a : Placement r) {i j : ι}

def loss (i : ι) := external Ω a.left a.start a.finish a.right (a.segment i)

def reading (flat i : ι) : Reading := ⟨(a.loss i).toReal, r.signed flat i⟩

theorem segment_anti : Antitone a.segment := by
  intro i j hij
  rw [a.piece i, a.piece j]
  exact cap_anti (r.outer_mono hij) _

theorem segment_apart (i : ι) : Apart (a.segment i) (join a.left a.right) := by
  rw [a.piece]
  exact cap_apart _ _

theorem outer_apart (i : ι) : Apart (r.outer i) (join a.left a.right) := by
  rw [← a.whole]
  exact cap_apart _ _

/-- The increase of one rail, with the corresponding segment contraction. -/
def wedge (side : Bool) (hij : i ≤ j)
    (he : r.moving (!side) i = r.moving (!side) j) : Wedge (spatialGain Ω) where
  L := a.left
  R := a.right
  D := a.start
  E := a.finish
  A₀ := a.segment i
  A₁ := a.segment j
  U₀ := r.moving side i
  U₁ := r.moving side j
  B := r.fixed side i
  left_disk := a.start_le j
  right_disk := a.finish_le j
  shrink := a.segment_anti hij
  grow := r.moving_mono side hij
  arms := a.arms
  left := (a.segment_apart i).mono le_rfl (le_join_left _ _)
  right := (a.segment_apart i).mono le_rfl (le_join_right _ _)
  opposite := by rw [RailFamily.fixed, he]; exact r.moving_apart side j
  wedge_arms := (a.outer_apart j).mono ((le_join_left _ _).trans_eq (r.outer_eq side j).symm) le_rfl
  fixed_arms := (a.outer_apart i).mono ((le_join_right _ _).trans_eq (r.outer_eq side i).symm) le_rfl
  test_left := a.left_test
  test_right := a.right_test
  test_arms := a.arms_test
  test_fixed := a.fixed_test side i
  segment₀ := by rw [a.piece, r.outer_eq side]
  segment₁ := by rw [a.piece, r.outer_eq side, RailFamily.fixed, ← he]; rfl
  whole₀ := (a.whole i).trans (r.outer_eq side i)
  whole₁ := by rw [a.whole, r.outer_eq side, RailFamily.fixed, ← he]; rfl

/-- Signed measurements match the actual capped increment. Finiteness
of the exterior passes in either direction along a finite local move. -/
theorem measures (v : Vacuum Ω) (flat : ι) (side : Bool) (hij : i ≤ j)
    (he : r.moving (!side) i = r.moving (!side) j)
    (hf : a.loss i ≠ ⊤ ∨ a.loss j ≠ ⊤) (ht : (a.wedge side hij he).total ≠ ⊤) :
    (a.wedge side hij he).Measures (a.reading flat i) (a.reading flat j) := by
  let w := a.wedge side hij he
  refine ⟨rfl, rfl, r.signed_move v flat side hij he, ?_, ht⟩
  rcases hf with hf | hf
  · exact (ENNReal.add_ne_top.mp ((w.exterior_add v.chain) ▸
      (show w.exterior w.A₀ ≠ ⊤ from hf))).1
  · exact hf

end Placement
end UniqueCFT.Entropy.PulseWord.Algebra
end
