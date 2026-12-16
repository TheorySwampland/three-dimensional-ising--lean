module

public import UniqueCFT.Entropy.Pulse.Variation.EnclosedZoom
public import UniqueCFT.Entropy.Pulse.Variation.Window
public import UniqueCFT.Entropy.Pulse.StationSlice

/-! A marked replacement has a compact boundary on a strict
spacelike graph in each of the two local comparison frames. Any
other section through this boundary gives the same open domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k t : ℝ} {s : Speed R h τ k} {l p q r : Path} {f : Shape}

theorem Outward.enclosed (hf : Outward s p f) (hw : Path.Straight (l++p++r)) :
    Slice.Enclosed (middlePiece R h τ k p f).body := by
  let i := (hf.admissible hw).pair
  have ha : Placed s l p r f i.val := ⟨rfl,neg_neg _⟩
  obtain ⟨F,hF⟩ := s.station_slice l p r hw i.val i.property ha hf
  have he := hF.ambient_border ha
  rw [← place_border] at he
  let a := duration h l
  let b := endBend h τ k l
  let c := endDrift h τ k l
  have hm := (F.bound.mono he he).moved (-a) (-b) (2*b*a-c)
  have hi : ∀ z : Point, move (-a) (-b) (2*b*a-c) (transport h τ k l z) = z :=
    move_inv _ _ _
  apply Slice.enclosed_body (middle_regular _ _ _ _ hf.lip)
  simpa only [image_image,hi,image_id'] using hm

theorem enclosed_view (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) (x c : ℝ) (ht : 0<t) :
    Slice.Enclosed (view p m.val R h τ k i x c t) := by
  apply enclosed_zoom R i x c ht
  rcases m.property with hm | hm
  · exact hm.enclosed hw
  rw [middle_endpoint _ _ _ _ he]
  exact hm.enclosed (other_straight he hw)

end UniqueCFT.Entropy.Pulse.Variation
end
