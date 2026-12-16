module

public import UniqueCFT.Geometry.Crown.Remote
public import UniqueCFT.Entropy.Inner.Rectangle.Opening
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Result
import Mathlib.Tactic.Linarith

/-! A single observation of the two tangency points. Opening the
conditioning region before cutting the wings pays for both disk
readings with fourteen separated information estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Entropy Entropy.Partition Entropy.Sweep.Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ} {g : Layout}
    {A B D : Set ℂ} {e : ℝ}

def Fees (g : Layout) (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (p : ι → ℂ) (e : ℝ) : Prop :=
  ∀ {P Q : Set ℂ}, g.Separated P Q → Budget U S (clip U p P) (clip U p Q) e

theorem Fees.cut (hc : g.Fees U S p e) :
    ConditionalCut U S (clip U p (g.wing false)) (clip U p (g.wing true))
      (clip U p g.joint) (clip U p (g.keep false)) (clip U p (g.keep true))
      (clip U p (g.guard false)) (clip U p (g.guard true))
      (fun j => clip U p (g.band false j)) (fun j => clip U p (g.band true j)) e := by
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,disjoint _ _ (g.wings_disjoint false),
    disjoint _ _ (g.wing_joint false),disjoint _ _ (g.wing_joint true),?_,?_,
    disjoint _ _ g.guard_disjoint,mono _ _ (fun _ hz => hz.1),mono _ _ (fun _ hz => hz.1),
    fun _ => mono _ _ (g.band_keep _ _),fun _ => mono _ _ (g.band_keep _ _),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (g.guard_exterior false)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (g.guard_exterior true)
  · rw [← clip_union]
    exact hc (g.guard_separated false)
  · rw [← clip_union]
    exact hc (g.guard_separated true)
  · intro j
    rw [← clip_union,← clip_compl]
    exact hc (g.band_separated false j)
  · intro j
    rw [← clip_union,← clip_compl]
    exact hc (g.band_separated true j)
  · simp only [← clip_union,← clip_sdiff]
    exact hc (g.far_separated false)
  · simp only [← clip_union,← clip_sdiff]
    exact hc (g.far_separated true)

theorem Split.initial (h : g.Split A B D) (hl : Law U S) (hc : g.Fees U S p e) :
    cmi (S ∅) (clip U p A) (clip U p B) (clip U p D) ≤
      cmi (S ∅) (clip U p (g.wing false)) (clip U p g.joint)
        (clip U p (g.wing true)) + e := by
  have hh : Budget U S (clip U p g.opening) (U \ (clip U p A ∪ clip U p B)) e := by
    rw [← clip_union,← clip_compl]
    apply hc
    intro z hz
    obtain ⟨hb,hs⟩ := g.opening_separated z hz
    exact ⟨hb,fun w hw => hs w fun hw' => hw (.inr (h.patch hw'))⟩
  have ha := mono U p h.inlet
  have hd := mono U p h.outlet
  have he := disjoint U p (g.wings_disjoint false)
  have ho := Entropy.Sweep.Inner.Polygon.Rectangle.opening hl (sub _ _ _) (sub _ _ _)
    (sub _ _ _) (mono U p (g.opening_patch.trans h.patch)) (he.mono ha hd)
    (disjoint U p h.left) (disjoint U p h.right) hh
  refine ho.trans (add_le_add ?_ le_rfl)
  apply move_condition (hl.submodular ∅ (Finset.empty_subset _)) ha hd _ _ he
  · rw [← clip_sdiff]
    exact mono _ _ h.bridge
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact mono _ _ h.remaining

def endGap (g : Layout) (U : Finset ι) (p : ι → ℂ) (S : Finset ι → ℝ) (j : Bool) :=
  cmi S (clip U p (g.endWing false j)) (clip U p (g.disk j)) (clip U p (g.endWing true j))

theorem Split.finite (h : g.Split A B D) (hl : Law U S) (hc : g.Fees U S p e) :
    cmi (S ∅) (clip U p A) (clip U p B) (clip U p D) ≤
      14*e + g.endGap U p (S ∅) true + g.endGap U p (S ∅) false := by
  have ho := h.initial hl hc
  have ht := hl.conditional_cut hc.cut
  have hb := hc g.group_separated
  simp only [group,clip_union] at hb
  have hf := hl.conditional_split_sharp _ _ _ _ _ _ hb
  have he (i : Bool) : clip U p (g.keep i) ∪ clip U p (g.guard i) =
      clip U p (g.endWing i true) ∪ clip U p (g.endWing i false) := by
    rw [← clip_union,g.retained_split,clip_union]
  rw [he,he] at ht
  rw [joint,clip_union] at ht ho
  unfold endGap
  linarith only [ho,ht,hf]

end UniqueCFT.Geometry.Crown.Layout
end
