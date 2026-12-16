module

public import UniqueCFT.Entropy.Pulse.Variation.Finite
public import UniqueCFT.Entropy.Pulse.Variation.Physical

/-! The relative commutant at every intermediate shape agrees with
the open local domain. The two placements are thus related by a single
change of frame for every pair of indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra FiniteArm
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {l p q r : Path}

theorem piece_on_pair (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hl : Local N.alg) (hg : Gluing N R h τ k)
    (hd : CappedAll N R h) (c : DiskSeam u R) (V : RailMotion N Ω R)
    (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (j : Index s p q) :
    let z := c.station V l p r
    let A := piece N R h τ k l p j.val
    Apart A z.both ∧ z.start ≤ A ∧ z.finish ≤ A ∧
      cap A z.both = exterior N (pair he hw j).val := by
  rcases j.property with hj | hj
  · exact piece_rejoins hp hc hl hg c V hw hj (pair he hw j).property (placed he hw j)
      (hd _ _ (pair he hw j).property)
  have hw' := other_straight he hw
  let b := (hj.admissible hw').pair
  have hb : Placed s l q r j.val b.val := ⟨rfl,neg_neg _⟩
  have hu : (pair he hw j).val.g = b.val.g := by
    rw [pair_upper,displaced_eq s he,hb.upper]
  have hk : (pair he hw j).val.k = b.val.k := by
    rw [pair_lower,displaced_eq s he,← hb.lower,neg_neg]
  have hh : duration h (l++p++r) = duration h (l++q++r) := by
    rw [duration,duration,Path.endpoint_wrap he l r]
  have hx : exterior N (pair he hw j).val = exterior N b.val := by
    simp only [exterior,Rails.upper,Rails.lower,hu,hk,hh]
  have hy : piece N R h τ k l p j.val = piece N R h τ k l q j.val := by
    rw [piece,piece,middle_endpoint _ _ _ _ he]
  rw [c.station_eq V he l r,hx,hy]
  exact piece_rejoins hp hc hl hg c V hw' hj b.property hb (hd _ _ b.property)

variable [TopologicalSpace.SeparableSpace H] {d : Rejoins c V s} {D : RailSchedule N Ω R}
    {v : Vacuum Ω}

theorem segments (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hg : Gluing N R h τ k) (hd : CappedAll N R h) (ht : TubeDuality N s)
    (hf : FiniteContact N Ω R) (hr : (spatialGain Ω).Represents Ω) (e : FiniteMoves d D v) : Segments d D v := by
  intro l p q r he hw j
  let x := deformation d he hw
  let w := x.rejoins D v
  obtain ⟨ha,hs,hu,hc'⟩ := piece_on_pair hp hc D.local_net hg hd c V he hw j
  have hz := e.loss_finite hr hg ht hf he hw j
  have hfin := (w.loss_iff (i := j) v hr ha hs hu hc').mp hz
  have hseg := w.segment_eq (i := j) v hr ha hs hu hfin hc'
  have hlip : ∀ i, Layer.Lip (j.val i) := j.property.elim (·.lip) (·.lip)
  exact hseg.trans (V.placed_eq u l (middle_regular _ _ _ _ hlip).open_body)

end UniqueCFT.Entropy.Pulse.Variation
end
