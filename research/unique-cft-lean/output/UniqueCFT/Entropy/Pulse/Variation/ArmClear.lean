module

public import UniqueCFT.Entropy.Pulse.Variation.Arms
public import UniqueCFT.Entropy.Pulse.Variation.Channel
public import UniqueCFT.Entropy.Pulse.Variation.Endpoint
public import UniqueCFT.Entropy.Pulse.ArmBody
public import UniqueCFT.Geometry.Pulse.SliceClosure
public import UniqueCFT.Geometry.Pulse.RailPieceCompact

/-! In each of the two null planes the interior of the marked span
lies beyond the projected closed exterior arms. A common spacelike
section gives strict separation from their full closures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {i : Rails (2*R) (duration h (l++p++r))} {F : Slice} {x : ℝ}

theorem Placed.arm_pair (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) :
    arms R h τ k l p r = (railFrame R '' (leftArmPiece h τ k l i).body) ∪
      (railFrame R '' (rightArmPiece h τ k (l++p) i).body) := by
  rw [ha.left_body hf,ha.right_body hf hw]
  rfl

theorem Placed.arm_channel (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r i F) :
    arms R h τ k l p r ⊆ i.channel := by
  rw [ha.arm_pair hf hw]
  exact union_subset hF.left_channel hF.right_channel

theorem Placed.arms_compact (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r i F) :
    IsCompact (closure (arms R h τ k l p r)) := by
  rw [ha.arm_pair hf hw,closure_union]
  exact ((leftArmPiece_regular h τ k l i).compact i hF.left_channel).union
    ((rightArmPiece_regular h τ k (l++p) i).compact i hF.right_channel)

private theorem away {a : RailPiece R} {q y : Point} (ha : a.Regular)
    (hb : a.border ⊆ F.graph) (hy : y ∈ F.graph) (hm : a.margin y.2 < 0)
    (hq : q ∈ closure (railFrame R '' a.body)) : spacelike q (railFrame R y) := by
  have hs : closure a.body ⊆ {z : Point | 0 ≤ a.margin z.2} :=
    closure_minimal (fun _ h => h.1.le)
      (isClosed_le continuous_const (ha.continuous_margin.comp continuous_snd))
  have he : railFrame R q ∈ closure a.body := by
    have h := image_closure_subset_closure_image (continuous_railFrame R)
      (mem_image_of_mem (railFrame R) hq)
    simpa only [image_image,railFrame_twice,image_id'] using h
  rw [← spacelike_railFrame R,railFrame_twice]
  exact Slice.separate_closure (fun _ hx _ hz hn => ha.graph_mem hb hz (ha.causal hb hx hz hn))
    he hy (fun h => hm.not_ge (hs h))

theorem marked_interior (s : Speed R h τ k) (hw : Path.Straight (l++p++r)) (j : Bool)
    (hx : x ∈ Ioo (offset R h τ k l j) (offset R h τ k (l++p) j)) :
    x ∈ Ioo 0 (duration h (l++p++r)) := by
  have h : offset R h τ k (l++p++r) j = duration h (l++p++r) := by
    obtain ⟨n,hn⟩ := hw
    simp only [offset,endBend,hn,Path.horizontal,Path.coords]
    simp
  rw [offset_append] at h
  exact ⟨(offset_nonneg s _ _).trans_lt hx.1,
    hx.2.trans_le ((le_add_of_nonneg_right (offset_nonneg s r j)).trans_eq h)⟩

theorem Placed.arm_clear (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r i F) (j : Bool)
    (hx : x ∈ Ioo (offset R h τ k l j) (offset R h τ k (l++p) j)) :
    ∀ q ∈ closure (arms R h τ k l p r), spacelike q (railFrame R (armTrace i j x)) := by
  have hm : armTrace i j x ∈ F.graph := by cases j; exact hF.lower x; exact hF.upper x
  rw [ha.arm_pair hf hw,closure_union]
  rintro q (hq|hq)
  · refine away (leftArmPiece_regular h τ k l i) hF.left_border hm ?_ hq
    refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (sub_neg.mpr ?_)
    have hv : (transport h τ k l (rim R false (orient j R))).2.1 = offset R h τ k l j := by
      cases j <;> simp [transport,move,rim,offset,mul_comm]
    exact hv.trans_lt hx.1
  · refine away (rightArmPiece_regular h τ k (l++p) i) hF.right_border hm ?_ hq
    refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (sub_neg.mpr ?_)
    have hv : (transport h τ k (l++p) (rim R true (orient j R))).2.1 =
        offset R h τ k (l++p) j := by
      cases j <;> simp [transport,move,rim,offset,mul_comm]
    exact hx.2.trans_eq hv.symm

theorem Placed.upper_clear (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r i F)
    (hx : x ∈ Ioo (offset R h τ k l true) (offset R h τ k (l++p) true)) :
    ∀ q ∈ closure (arms R h τ k l p r), spacelike q (0,x,i.g x) := by
  simpa only [armTrace,railFrame,orient_true,sub_self,sub_sub_cancel,ite_true] using
    ha.arm_clear hf hw hF true hx

theorem Placed.lower_clear (ha : Placed s l p r f i) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r i F)
    (hx : x ∈ Ioo (offset R h τ k l false) (offset R h τ k (l++p) false)) :
    ∀ q ∈ closure (arms R h τ k l p r), spacelike q (2*R,x,i.k x) := by
  simpa [armTrace,railFrame,two_mul] using ha.arm_clear hf hw hF false hx

end UniqueCFT.Entropy.Pulse.Variation
end
