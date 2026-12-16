module

public import UniqueCFT.Geometry.Sector.Puncture
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straightening one null generator

A null rotation followed by spatial reflection places the distinguished
tip at coordinate zero on the flat cut. The entire part where separation
from that tip can fail lies on the positive side of the new plane.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Pulse Set

def flatten (z : ℝ) (p : Point) : Point :=
  railFrame 0 (weylMove 0 (-z) p)

theorem flatten_surjective (z : ℝ) : Function.Surjective (flatten z) := by
  intro p
  refine ⟨weylMove (-0) (- -z) (railFrame 0 p), ?_⟩
  rw [flatten, weylMove_inv, railFrame_twice]

@[fun_prop] theorem continuous_flatten (z : ℝ) : Continuous (flatten z) := by
  unfold flatten weylMove nullMove
  fun_prop

theorem open_flatten (z : ℝ) {T : Set Point} (ht : IsOpen T) :
    IsOpen (flatten z '' T) := by
  have he : flatten z '' T = (fun p => weylMove (-0) (- -z) (railFrame 0 p)) ⁻¹' T := by
    ext p
    constructor
    · rintro ⟨p,hp,rfl⟩
      have h := weylMove_inv (-0) (- -z) p
      simp only [neg_neg] at h
      simpa only [mem_preimage, flatten, railFrame_twice, neg_neg, h] using hp
    · intro hp
      exact ⟨_, hp, by rw [flatten, weylMove_inv, railFrame_twice]⟩
  rw [he]
  exact ht.preimage (by unfold weylMove nullMove; fun_prop)

theorem flatten_depth (z : ℝ) (p : Point) : (flatten z p).2.2 = depth 0 p := rfl

theorem flatten_spacelike (z : ℝ) (p q : Point) :
    spacelike (flatten z p) (flatten z q) ↔ spacelike p q := by
  rw [flatten, flatten, spacelike_railFrame]
  simp only [spacelike, weylMove, nullMove]
  ring_nf

theorem flatten_tip (z B t : ℝ) :
    flatten z (tip B t) = (-(B * (t-z)^2), B * (t-z), B) := by
  simp only [flatten, tip, railFrame, weylMove, nullMove, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem exterior_flatten_iff {A : ℝ} (ha : 0 < A) (z : ℝ) (p : Point) :
    p ∈ exterior A ↔ A < (flatten z p).2.2 ∧
      0 < (flatten z p).1 * (flatten z p).2.2 + (flatten z p).2.1^2 := by
  rw [flatten_depth]
  refine and_congr_right fun h => ?_
  have hp := ha.trans h
  change p.2.2 - p.2.1^2 / depth 0 p < 0 ↔ _
  rw [sub_neg, lt_div_iff₀ hp]
  simp only [flatten, railFrame, weylMove, nullMove, depth]
  constructor <;> intro h <;> linarith only [h]

def side (A B : ℝ) (Z : Finset ℝ) (z : ℝ) : Set Point :=
  punctured A B Z ∩ {p | 0 < (flatten z p).1}

theorem isOpen_side {A : ℝ} (ha : 0 < A) (B : ℝ) (Z : Finset ℝ) (z : ℝ) :
    IsOpen (side A B Z z) :=
  (isOpen_punctured ha _ _).inter (isOpen_lt continuous_const (continuous_flatten z).fst)

theorem punctured_cover {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (Z : Finset ℝ) (z : ℝ) [DecidableEq ℝ] :
    punctured A B Z ⊆ punctured A B (insert z Z) ∪ side A B Z z := by
  intro p hp
  by_cases hz : 0 < (flatten z p).1
  · exact Or.inr ⟨hp, hz⟩
  left
  refine ⟨hp.1, ?_⟩
  rw [Finset.forall_mem_insert]
  refine ⟨?_, hp.2⟩
  rw [← flatten_spacelike z, flatten_tip]
  have he := ((exterior_flatten_iff ha z p).mp hp.1).2
  simp only [spacelike, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, sub_zero]
  linarith only [he, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz) hb.le]

end UniqueCFT.Geometry.Sector
end
