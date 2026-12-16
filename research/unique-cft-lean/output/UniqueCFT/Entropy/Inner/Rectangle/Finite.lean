module

public import UniqueCFT.Entropy.Inner.Rectangle.Initial
public import UniqueCFT.Entropy.Inner.Rectangle.Budget
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Result
import Mathlib.Tactic.Linarith

/-! Finite conditional information across the middle rectangle is
bounded by two disk contacts. The coefficient counts one opening,
twelve units for the guarded cuts and one final separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ} {s e : ℝ}

def diskGap (U : Finset ι) (pos : ι → ℂ) (S : Finset ι → ℝ) (s : ℝ) (j : Bool) :=
  cmi S (clip U pos (left s j)) (clip U pos (disk s j)) (clip U pos (right s j))

theorem extend_disk (h : Law U S) (hs : 0 < s) (j : Bool) :
    cmi (S ∅) (clip U pos (endWing s false j)) (clip U pos (disk s j))
      (clip U pos (endWing s true j)) ≤ diskGap U pos (S ∅) s j :=
  (h.submodular ∅ (Finset.empty_subset _)).cmi_mono
    (mono _ _ (end_left hs j)) (mono _ _ (end_right hs j))
    (disjoint _ _ (arms_disjoint s j))

theorem finite (h : Law U S) (hc : Fees U S pos s e) (hs : 0 < s) :
    firstGap U pos (S ∅) s ≤
      14*e + diskGap U pos (S ∅) s true + diskGap U pos (S ∅) s false := by
  have ho := initial h hc hs
  have ht := h.conditional_cut (hc.conditional hs)
  have hf := h.conditional_split_sharp _ _ _ _ _ _ (hc.split_budget hs)
  have he (i : Bool) : clip U pos (keep s i) ∪ clip U pos (guard s i) =
      clip U pos (endWing s i true) ∪ clip U pos (endWing s i false) := by
    rw [← clip_union,retained_split hs,clip_union]
  rw [he,he] at ht
  rw [joint,clip_union] at ht ho
  have hl := extend_disk (pos := pos) h hs true
  have hr := extend_disk (pos := pos) h hs false
  linarith only [ho,ht,hf,hl,hr]

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
