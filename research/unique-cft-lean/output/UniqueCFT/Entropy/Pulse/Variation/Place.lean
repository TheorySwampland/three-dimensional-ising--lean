module

public import UniqueCFT.Entropy.Pulse.Variation.Middle
public import UniqueCFT.Entropy.Pulse.Variation.Station
public import UniqueCFT.Entropy.Pulse.Variation.Translate
public import UniqueCFT.Entropy.Pulse.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local segment is the same geometric open set in every
completion of a fixed replacement. Both its lateral arcs and its
projected margin are carried into the full word by the initial frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {a : Rails (2*R) (duration h (l++p++r))} {F : Slice}

theorem ambient_span (R h τ k : ℝ) (l p : Path) (f : Shape) (i : Bool) :
    (ambient R h τ k l p f).span i =
      Icc (offset R h τ k l i) (offset R h τ k (l++p) i) := by
  cases i <;> simp [RailPiece.span,ambient,rim,move,transport,offset,mul_comm]

theorem place_side (R h τ k : ℝ) (l p : Path) (f : Shape) (i : Bool) (x : ℝ) :
    transport h τ k l ((middlePiece R h τ k p f).side i x) =
      (ambient R h τ k l p f).side i (x + offset R h τ k l i) := by
  simp only [RailPiece.side,middlePiece,transport,move,ambient,add_sub_cancel_right,shear,offset,
    Prod.mk.injEq]
  exact ⟨by ring,by ring,trivial⟩

theorem place_border (R h τ k : ℝ) (l p : Path) (f : Shape) :
    transport h τ k l '' (middlePiece R h τ k p f).border = (ambient R h τ k l p f).border := by
  rw [RailPiece.border,RailPiece.border,image_union,image_union,image_iUnion]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) (iUnion_congr fun i => ?_)
  · rw [image_image]
    rfl
  · rw [image_image]
    refine congrArg (· '' Icc (-R) R) (funext fun u => ?_)
    exact (transport_append h τ k l p (rim R true u)).symm
  rw [middle_span,ambient_span,offset_append,image_image]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x + offset R h τ k l i,
      ⟨le_add_of_nonneg_left hx.1, by linarith only [hx.2]⟩,(place_side _ _ _ _ _ _ _ _ _).symm⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x - offset R h τ k l i, ⟨sub_nonneg.mpr hx.1, by linarith only [hx.2]⟩,?_⟩
    dsimp only
    rw [place_side, sub_add_cancel]

theorem place_margin (R h τ k : ℝ) (l p : Path) (f : Shape) (z : Point) :
    0 < (ambient R h τ k l p f).margin (transport h τ k l z).2 ↔
      0 < (middlePiece R h τ k p f).margin z.2 := by
  rw [ambient_margin,middle_margin,duration_append,endBend_append]
  simp only [transport,move,add_mul]
  constructor <;> rintro ⟨hu,hl,hr⟩ <;>
    exact ⟨hu,by linarith only [hl],by linarith only [hr]⟩

theorem place_mem (R h τ k : ℝ) (l p : Path) (f : Shape) (z : Point) :
    transport h τ k l z ∈ (ambient R h τ k l p f).body ↔ z ∈ (middlePiece R h τ k p f).body := by
  simp only [RailPiece.body,mem_ofPred_eq,place_margin,← place_border,forall_mem_image,
    transport_spacelike]

theorem place_body (R h τ k : ℝ) (l p : Path) (f : Shape) :
    transport h τ k l '' (middlePiece R h τ k p f).body = (ambient R h τ k l p f).body := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun z => (place_mem _ _ _ _ _ _ _ z).mpr
  intro z hz
  let y := move (-duration h l) (-endBend h τ k l)
    (2*endBend h τ k l*duration h l - endDrift h τ k l) z
  have he : transport h τ k l y = z := move_right_inv _ _ _ _
  exact ⟨y,(place_mem _ _ _ _ _ _ _ _).mp (he.symm ▸ hz),he⟩

theorem StationGraph.ambient_border (hg : StationGraph s l p r a F) (ha : Placed s l p r f a) :
    (ambient R h τ k l p f).border ⊆ F.graph := by
  rintro _ ((⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | hz)
  · exact hg.start u hu
  · exact hg.finish u hu
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
  rw [ambient_span,offset_append] at hx
  let y := x - offset R h τ k l i
  have hy : y ∈ Icc 0 (offset R h τ k p i) :=
    ⟨sub_nonneg.mpr hx.1, by unfold y; linarith only [hx.2]⟩
  have he : y + offset R h τ k l i = x := sub_add_cancel _ _
  rw [← he]
  cases i
  · have hb := hg.lower (y + offset R h τ k l false)
    rw [ha.lower_segment hy] at hb
    simpa only [RailPiece.side,ambient,add_sub_cancel_right,orient_false] using hb
  · have hb := hg.upper (y + offset R h τ k l true)
    rw [ha.upper_segment hy] at hb
    simpa only [RailPiece.side,ambient,add_sub_cancel_right,orient_true] using hb

end UniqueCFT.Entropy.Pulse.Variation
end
