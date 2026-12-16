module

public import UniqueCFT.Entropy.Pulse.Variation.Family
public import UniqueCFT.Entropy.Pulse.Variation.Physical
public import UniqueCFT.Entropy.Pulse.Variation.ArmClear

/-! The changed middle and the stationary arms occupy disjoint parts
of a common graph. The same projected margin places the middle inside
the full capped region, so it misses both planar tails as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice}

private theorem adjacent_pieces {a b : RailPiece R} (ha : a.Regular) (hb : b.Regular)
    (h₁ : a.border ⊆ F.graph) (h₂ : b.border ⊆ F.graph) (he : a.right = b.left) :
    ∀ x ∈ railFrame R '' a.body, ∀ y ∈ railFrame R '' b.body, spacelike x y := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [spacelike_railFrame]
  by_contra hn
  obtain ⟨z,hz,hx',hy'⟩ := F.common_causal hn
  have hr := (RailPiece.margin_pos.mp (ha.causal h₁ hx hz hx')).2.2
  rw [he] at hr
  exact hr.not_gt (RailPiece.margin_pos.mp (hb.causal h₂ hy hz hy')).2.1

theorem StationGraph.middle_capped (hF : StationGraph s l p r i F)
    (hw : Path.Straight (l++p++r)) (ha : Placed s l p r f i) (hf : Outward s p f) :
    railFrame R '' (transport h τ k l '' (middlePiece R h τ k p f).body) ⊆ i.capped := by
  rw [place_body,← hF.whole_eq]
  apply image_mono
  intro x hx
  refine ⟨ambient_whole_margin s hw hx.1,fun y hy => ?_⟩
  by_contra hn
  have hz := (ambient_regular _ _ _ _ _ hf.lip).causal (hF.ambient_border ha)
    hx (hF.whole_border hy) hn
  exact (wholePiece_regular i).edge_excluded hy (ambient_whole_margin s hw hz)

private theorem placed_channel (hw : Path.Straight (l++p++r)) (hi : i.Guarded)
    (ha : Placed s l p r f i) (hf : Outward s p f) :
    let A := railFrame R '' (transport h τ k l '' (middlePiece R h τ k p f).body)
    A ⊆ i.channel ∧ arms R h τ k l p r ⊆ i.channel ∧
      (∀ x ∈ A, ∀ y ∈ arms R h τ k l p r, spacelike x y) ∧
      (∀ x ∈ A, ∀ y ∈ tails (2*R) (duration h (l++p++r)), spacelike x y) := by
  obtain ⟨F,hF⟩ := s.station_slice l p r hw i hi ha hf
  have hm := ambient_regular (R := R) h τ k l p hf.lip
  have hl := adjacent_pieces (leftArmPiece_regular _ _ _ _ _) hm hF.left_border
    (hF.ambient_border ha) rfl
  have hr := adjacent_pieces hm (rightArmPiece_regular _ _ _ _ _) (hF.ambient_border ha)
    hF.right_border rfl
  refine ⟨hF.middle_channel ha hf,ha.arm_channel hf hw hF,?_,
    fun _ hx _ hy => Rails.capped_tails (hF.middle_capped hw ha hf hx) hy⟩
  rw [place_body,ha.arm_pair hf hw]
  rintro x hx y (hy|hy)
  · exact space_symm (hl _ hy _ hx)
  · exact hr _ hx _ hy

theorem inside_channel (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) :
    let z := (pair he hw m).val
    let A := railFrame R '' (transport h τ k l '' (middlePiece R h τ k p m.val).body)
    A ⊆ z.channel ∧ arms R h τ k l p r ⊆ z.channel ∧
      (∀ x ∈ A, ∀ y ∈ arms R h τ k l p r, spacelike x y) ∧
      (∀ x ∈ A, ∀ y ∈ tails (2*R) (duration h (l++p++r)), spacelike x y) := by
  rcases m.property with hm|hm
  · exact placed_channel hw (pair he hw m).property (placed he hw m) hm
  have hw' := other_straight he hw
  let b := (hm.admissible hw').pair
  have hb : Placed s l q r m.val b.val := ⟨rfl,neg_neg _⟩
  have hu : (pair he hw m).val.g = b.val.g := by
    rw [pair_upper,displaced_eq s he,hb.upper]
  have hk : (pair he hw m).val.k = b.val.k := by
    rw [pair_lower,displaced_eq s he,← hb.lower,neg_neg]
  have ht : duration h (l++p++r) = duration h (l++q++r) := by
    rw [duration,duration,Path.endpoint_wrap he l r]
  have hc : (pair he hw m).val.channel = b.val.channel := by
    simp only [Rails.channel,hu,hk]
  have ha : arms R h τ k l p r = arms R h τ k l q r := by
    simp only [arms,transport_eq_of_endpoint h τ k he]
  dsimp only
  rw [middle_endpoint R h τ k he,hc,ha,ht]
  exact placed_channel hw' b.property hb hm

end UniqueCFT.Entropy.Pulse.Variation
end
