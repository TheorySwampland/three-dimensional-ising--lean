module

public import UniqueCFT.Geometry.Pulse.RailPiece
public import UniqueCFT.Geometry.Pulse.RailFrame
public import UniqueCFT.Geometry.Pulse.RailPair

/-! The horizontal bounds of the two rims and the vertical bounds of
the two rails place the entire closure of a segment in a compact box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L : ℝ} {a : RailPiece R} {p : Point}

theorem Rails.channel_heights (i : Rails (2*R) L) (hp : p ∈ i.channel) :
    p.1 ∈ Icc 0 (2*R) ∧ p.2.2 ∈ Icc (i.g p.2.1) (i.k p.2.1) := by
  have he : reflect (shiftRail (2*R) p) ∈ region (-i.k) := hp.2
  have hl : 0 < -(p.1-2*R) := pos_of_mem he
  refine ⟨⟨(pos_of_mem hp.1).le,(sub_neg.mp (neg_pos.mp hl)).le⟩,?_,?_⟩
  · simpa only [cover,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] using
      le_cover hp.1 p.2.1
  · simpa only [cover,reflect,shiftRail,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,
      add_zero,Pi.neg_apply,neg_le_neg_iff] using le_cover he p.2.1

theorem RailPiece.Regular.compact (ha : a.Regular) (i : Rails (2*R) L)
    (hi : railFrame R '' a.body ⊆ i.channel) :
    IsCompact (closure (railFrame R '' a.body)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (show Continuous (fun u => (a.left u).2.1) from ha.left_cont.snd.fst).continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (show Continuous (fun u => (a.right u).2.1) from ha.right_cont.snd.fst).continuousOn
  obtain ⟨M,hM⟩ := i.bounded_g
  obtain ⟨N,hN⟩ := i.bounded_k
  let D := Icc 0 (2*R) ×ˢ Icc (-B) C ×ˢ Icc (-M) N
  have hd : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hd.of_isClosed_subset isClosed_closure (closure_minimal ?_ hd.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hu,hx,hy⟩ := RailPiece.margin_pos.mp hz.1
  obtain ⟨hp,hl,hr⟩ := i.channel_heights (hi (mem_image_of_mem _ hz))
  have hb : |(a.left z.2.2).2.1| ≤ B := hB _ (abs_le.mp hu.le)
  have hc : |(a.right z.2.2).2.1| ≤ C := hC _ (abs_le.mp hu.le)
  exact ⟨hp,⟨(abs_le.mp hb).1.trans hx.le,hy.le.trans (abs_le.mp hc).2⟩,
    (abs_le.mp (hM _)).1.trans hl,hr.trans (abs_le.mp (hN _)).2⟩

end UniqueCFT.Geometry.Pulse
end
