module

public import UniqueCFT.Entropy.Pulse.Variation.Rail
public import UniqueCFT.Entropy.Pulse.Variation.Rejoin

/-! The same space of outward changes supplies deformations of both
physical placements, including the exact initial and final profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k : ℝ} {u : Frames N Ω h τ k}
    {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {l p q r : Path} {f : Shape}

theorem pair_upper (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) :
    (pair he hw j).val.g = displaced s l p r j.val true := rfl

theorem pair_lower (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) :
    (pair he hw j).val.k = -displaced s l p r j.val false := rfl

theorem Rejoins.on_pair (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) :
    let z := c.station V l p r
    ∃ A, Apart A z.both ∧ z.start ≤ A ∧ z.finish ≤ A ∧ cap A z.both = exterior N (pair he hw j).val := by
  rcases j.property with hj|hj
  · exact d hw hj (pair he hw j).property (placed he hw j)
  · have hw' := other_straight he hw
    let b := (hj.admissible hw').pair
    have hb : Placed s l q r j.val b.val := ⟨rfl,neg_neg _⟩
    have hu : (pair he hw j).val.g = b.val.g := by
      rw [pair_upper,displaced_eq s he,hb.upper]
    have hl : (pair he hw j).val.k = b.val.k := by
      rw [pair_lower,displaced_eq s he,← hb.lower,neg_neg]
    have hd : duration h (l++p++r) = duration h (l++q++r) := by
      rw [duration,duration,Path.endpoint_wrap he l r]
    have hx : exterior N (pair he hw j).val = exterior N b.val := by
      simp only [exterior,Rails.upper,Rails.lower,hu,hl,hd]
    rw [c.station_eq V he l r,hx]
    exact d hw' hj b.property hb

def deformation (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) : Deformation c V s l p q r (Index s p q) where
  rails := pair he hw
  mono := pair_mono he hw
  common := common he
  first := first s p q
  last := last s p q
  initial_upper := by rw [pair_upper,first,displaced_original,curve_true]
  initial_lower := by rw [pair_lower,first,displaced_original,curve_false,neg_neg]
  final_upper := by rw [pair_upper,last,displaced_other s he,curve_true]
  final_lower := by rw [pair_lower,last,displaced_other s he,curve_false,neg_neg]
  rejoin := d.on_pair he hw

variable [TopologicalSpace.SeparableSpace H]

abbrev family (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (D : RailSchedule N Ω R) (v : Vacuum Ω) :=
  (deformation d he hw).family D v

abbrev placement (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (D : RailSchedule N Ω R) (v : Vacuum Ω) :=
  (deformation d he hw).placement D v

theorem moving_eq (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (D : RailSchedule N Ω R) (v : Vacuum Ω)
    {j m : Index s p q} {i : Bool} (h : j.val i = m.val i) :
    (family d he hw D v).moving i j = (family d he hw D v).moving i m := by
  have hm : displaced s l p r j.val i = displaced s l p r m.val i := by
    funext x
    rw [displaced,displaced,h]
  cases i
  · change N.alg (pair he hw j).val.lower = N.alg (pair he hw m).val.lower
    simp only [Rails.lower,pair_lower,hm]
  · change N.alg (pair he hw j).val.upper = N.alg (pair he hw m).val.upper
    simp only [Rails.upper,pair_upper,hm]

theorem placed_segment (d : Rejoins c V s) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (D : RailSchedule N Ω R) (v : Vacuum Ω)
    (j : Index s p q) :
    (placement d he hw D v).segment j =
      cap (exterior N (pair he hw j).val) (c.station V l p r).both := rfl

end UniqueCFT.Entropy.Pulse.Variation
end
