module

public import UniqueCFT.Entropy.Pulse.Variation.LensCut
public import UniqueCFT.Entropy.Pulse.Variation.InsideChannel
public import UniqueCFT.Geometry.Pulse.RailPair

/-! The stationary background, both caps and the middle segment are on
the positive side of the normalized cut. This holds in both orientations
and for either word used to define the admissible changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k t L : ℝ} {l p q r : Path} {s : Speed R h τ k}

private def signedRail (z : Rails (2*R) L) (i : Bool) : Profile :=
  if i then z.g else -z.k

private theorem frontal_iff (R : ℝ) (i : Bool) (p : Point) (U : Set Point) :
    p ∈ frontal R i '' U ↔ frontal R i p ∈ U := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [frontal_twice]
  exact fun hp => ⟨_,hp,frontal_twice R i p⟩

private theorem moving_image (z : Rails (2*R) L) (i : Bool) :
    movingRegion z i = frontal R i '' opposite (signedRail z i) := by
  ext p
  rw [frontal_iff]
  cases i
  · change shiftRail (2*R) p ∈ region z.k ↔
      reflect (reflect (shiftRail (2*R) p)) ∈ region (- -z.k)
    rw [reflect_twice,neg_neg]
  · rfl

private theorem inside_frontal (z : Rails (2*R) L) (i : Bool) :
    z.channel ∪ movingRegion z (!i) ⊆ frontal R i '' region (signedRail z i) := by
  intro p hp
  rw [frontal_iff]
  cases i
  · exact hp.elim (fun hx => hx.2) (fun hx => z.upper_inside hx)
  · exact hp.elim (fun hx => hx.1) (fun hx => z.lower_inside hx)

private theorem signed_pair (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) :
    signedRail (pair he hw m).val i = displaced s l p r m.val i := by
  cases i
  · exact (placed he hw m).lower
  · rfl

theorem lens_moving (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    lens R h τ k l i x c t '' movingRegion (pair he hw m).val i =
      opposite (skyline s l p r m.val i x c t) := by
  rw [moving_image,signed_pair,lens_opposite R h τ k l i x c ht]
  rfl

private theorem lens_inside (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    let z := (pair he hw m).val
    lens R h τ k l i x c t '' (z.channel ∪ movingRegion z (!i)) ⊆
      region (skyline s l p r m.val i x c t) := by
  refine (image_mono (f := lens R h τ k l i x c t)
    (inside_frontal (pair he hw m).val i)).trans_eq ?_
  rw [signed_pair,lens_region R h τ k l i x c ht]
  rfl

theorem view_inside (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    view p m.val R h τ k i x c t ⊆ region (skyline s l p r m.val i x c t) := by
  rintro _ ⟨z,hz,rfl⟩
  refine lens_inside he hw m i x c ht ?_
  exact ⟨_,Or.inl ((inside_channel he hw m).1 (mem_image_of_mem _ (mem_image_of_mem _ hz))),
    lens_place _ _ _ _ _ _ _ _ _ _⟩

theorem screen_inside (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0 < t) :
    screen he hw m i x c t ⊆ region (skyline s l p r m.val i x c t) := by
  refine (image_mono ?_).trans (lens_inside he hw m i x c ht)
  exact union_subset (union_subset subset_union_right
    ((pair he hw m).val.tails_inside.trans subset_union_left))
    ((inside_channel he hw m).2.1.trans subset_union_left)

end UniqueCFT.Entropy.Pulse.Variation
end
