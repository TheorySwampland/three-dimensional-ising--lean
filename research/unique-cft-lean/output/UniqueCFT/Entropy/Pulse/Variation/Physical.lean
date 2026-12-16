module

public import UniqueCFT.Entropy.Pulse.Variation.Contain
public import UniqueCFT.Entropy.Pulse.ArmBody
public import UniqueCFT.Entropy.Pulse.StationSlice
public import UniqueCFT.Entropy.Pulse.CappedTransfer

/-! A deformation can be read with the actual stationary arms and
both marked disks. The middle witness is the geometric open segment
in the frame of its first disk. No finiteness of the cut losses or
duality of a deformed local segment is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open Sweep (CircleCover)

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {u : Frames N Ω h τ k}

private theorem split_apart (hl : Local N.alg) {a b : RailPiece R}
    (ha : a.Regular) (hb : b.Regular) (h₁ : a.border ⊆ F.graph)
    (h₂ : b.border ⊆ F.graph) (he : a.right = b.left) :
    Apart (N.alg (railFrame R '' a.body)) (N.alg (railFrame R '' b.body)) := by
  refine Apart.symm (hl _ _ (isOpen_railFrame _ ha.open_body) (isOpen_railFrame _ hb.open_body) ?_)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [spacelike_railFrame]
  by_contra hn
  obtain ⟨z,hz,hx',hy'⟩ := F.common_causal hn
  have hr := (RailPiece.margin_pos.mp (ha.causal h₁ hx hz hx')).2.2
  rw [he] at hr
  exact hr.not_gt (RailPiece.margin_pos.mp (hb.causal h₂ hy hz hy')).2.1

namespace StationGraph

variable (hF : StationGraph s l p r i F)
include hF

theorem piece_apart (hl : Local N.alg) (c : DiskSeam u R) (V : RailMotion N Ω R)
    (hw : Path.Straight (l++p++r)) (ha : Placed s l p r f i) (hf : Outward s p f) :
    Apart (piece N R h τ k l p f) (c.station V l p r).both := by
  have hm := ambient_regular (R := R) h τ k l p hf.lip
  have h₁ := split_apart hl (leftArmPiece_regular _ _ _ _ _) hm hF.left_border
    (hF.ambient_border ha) rfl
  have h₂ := split_apart hl hm (rightArmPiece_regular _ _ _ _ _) (hF.ambient_border ha)
    hF.right_border rfl
  rw [ha.left_body hf,← place_body] at h₁
  rw [ha.right_body hf hw,← place_body] at h₂
  exact h₁.symm.join_right h₂

theorem piece_join (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hg : Gluing N R h τ k) (c : DiskSeam u R) (V : RailMotion N Ω R)
    (hw : Path.Straight (l++p++r)) (ha : Placed s l p r f i) (hf : Outward s p f) :
    join (piece N R h τ k l p f) (c.station V l p r).both = N.alg i.capped := by
  refine le_antisymm (join_le.mpr ⟨hF.inside hp V hw ha hf,?_⟩) ?_
  · have he : i ≤ s.rails hw := ha.le hf
    exact ((le_join_right _ _).trans_eq (V.segment_join u hg l p r)).trans
      ((s.whole_le_capped N hw).trans (N.mono (Rails.capped_anti he)))
  · have he := conjugate_mono V.op (hF.recover ha hf hp hc u)
    rw [conjugate_join,conjugate_join,V.image _ (wholePiece_regular i).open_body,
      V.image _ (ambient_regular _ _ _ _ _ hf.lip).open_body,
      V.image _ (leftArmPiece_regular _ _ _ _ _).open_body,
      V.image _ (rightArmPiece_regular _ _ _ _ _).open_body,hF.whole_eq,← place_body,
      ha.left_body hf,ha.right_body hf hw] at he
    exact he

end StationGraph

theorem piece_rejoins (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hl : Local N.alg) (hg : Gluing N R h τ k) (c : DiskSeam u R) (V : RailMotion N Ω R)
    (hw : Path.Straight (l++p++r)) (hf : Outward s p f) (hi : i.Guarded)
    (ha : Placed s l p r f i) (hd : (N.alg i.capped).commutant = exterior N i) :
    let z := c.station V l p r
    let A := piece N R h τ k l p f
    Apart A z.both ∧ z.start ≤ A ∧ z.finish ≤ A ∧ Algebra.cap A z.both = exterior N i := by
  obtain ⟨F,hF⟩ := s.station_slice l p r hw i hi ha hf
  have he := hf.segment_le hp hc V u l
  exact ⟨hF.piece_apart hl c V hw ha hf, (le_join_left _ _).trans he,
    (V.finish_le u hg l p).trans he,
    (congrArg VonNeumannAlgebra.commutant (hF.piece_join hp hc hg c V hw ha hf)).trans hd⟩

def CappedAll (N : Net H) (R h : ℝ) : Prop :=
  ∀ w : Path, ∀ i : Rails (2*R) (duration h w), i.Guarded →
    (N.alg i.capped).commutant = exterior N i

theorem rejoins (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hl : Local N.alg) (hg : Gluing N R h τ k)
    (hd : CappedAll N R h) (c : DiskSeam u R) (V : RailMotion N Ω R)
    (s : Speed R h τ k) : Rejoins c V s := by
  intro l p r f i hw hf hi ha
  exact ⟨piece N R h τ k l p f,piece_rejoins hp hc hl hg c V hw hf hi ha (hd _ _ hi)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
