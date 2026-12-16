module

public import UniqueCFT.Entropy.Inner.Rectangle.Side
import Mathlib.Tactic.Linarith

/-! After the middle of each wing has been discarded, every retained
site and every restored guard belongs to the height of exactly one
disk. The corresponding horizontal sweep contains the whole wing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Set

variable {s : ℝ} {i j : Bool} {z : ℂ}

theorem keep_height (hs : 0 < s) (hk : z ∈ keep s i) : 980*s < |z.im| := by
  rcases hk.2 with hx|hy
  · rw [axis_pos hk.1.2.2.2] at hx
    by_contra! hn
    exact hk.1.2.1 ⟨by linarith,by linarith,fun _ => hn⟩
  · linarith only [hs,hy]

theorem retained (hs : 0 < s) (h : z ∈ keep s i ∪ guard s i) :
    0 < axis i z.re ∧ |z.re| ≤ 5001*s ∧ 980*s < |z.im| ∧
      |z.im| < 1000*s ∧ z ∉ joint s := by
  rcases h with hk|hg
  · exact ⟨hk.1.2.2.2,by linarith only [hs,hk.1.1.1],keep_height hs hk,hk.1.1.2,hk.1.2.2.1⟩
  · have hx : 0 < axis i z.re := by linarith only [hs,hg.2.1]
    exact ⟨hx,(axis_pos hx).symm.trans_le hg.2.2.1,
      by linarith only [hs,hg.2.2.2.1],by linarith only [hs,hg.2.2.2.2],
      fun hj => guard_exterior hs i hg (Or.inr hj)⟩

theorem retained_split (hs : 0 < s) (i : Bool) :
    keep s i ∪ guard s i = endWing s i true ∪ endWing s i false := by
  ext z
  constructor
  · intro hz
    have hp : 0 < |z.im| := by linarith only [hs,(retained hs hz).2.2.1]
    rcases axis_choice z.im with he|he
    · exact Or.inl ⟨hz, hp.trans_eq he.symm⟩
    · exact Or.inr ⟨hz, hp.trans_eq he.symm⟩
  · exact fun h => h.elim (fun h => h.1) (fun h => h.1)

theorem end_height (hs : 0 < s) (h : z ∈ endWing s i j) :
    980*s < axis j z.im ∧ axis j z.im < 1000*s := by
  rw [axis_pos h.2]
  exact ⟨(retained hs h.1).2.2.1,(retained hs h.1).2.2.2.1⟩

theorem end_left (hs : 0 < s) (j : Bool) : endWing s false j ⊆ left s j := by
  intro z hz
  have hx := retained hs hz.1
  have h₁ : 0 < -z.re := hx.1
  have h₂ := (abs_le.mp hx.2.1).1
  have hy := end_height hs hz
  have hc := chord_pos (row_iff.mpr hy)
  refine ⟨mem_lifted.mpr ⟨hy,by linarith only [hs,h₂,hc],by linarith only [h₁,hc]⟩,?_⟩
  cases j
  · exact fun h => hx.2.2.2.2 (Or.inr h)
  · exact fun h => hx.2.2.2.2 (Or.inl h)

theorem end_right (hs : 0 < s) (j : Bool) : endWing s true j ⊆ right s j := by
  intro z hz
  have hx := retained hs hz.1
  have h₁ : 0 < z.re := hx.1
  have h₂ := (abs_le.mp hx.2.1).2
  have hy := end_height hs hz
  have hc := chord_pos (row_iff.mpr hy)
  refine ⟨mem_lifted.mpr ⟨hy,by linarith only [h₁,hc],by linarith only [hs,h₂,hc]⟩,?_⟩
  cases j
  · exact fun h => hx.2.2.2.2 (Or.inr h)
  · exact fun h => hx.2.2.2.2 (Or.inl h)

theorem arms_disjoint (s : ℝ) (j : Bool) : Disjoint (left s j) (right s j) := by
  refine Set.disjoint_left.mpr fun z hl hr => hl.2 ?_
  obtain ⟨hy,_,hx⟩ := mem_lifted.mp hl.1
  exact mem_lifted.mpr ⟨hy,(mem_lifted.mp hr.1).2.1,hx⟩

def group (s : ℝ) (j : Bool) := endWing s false j ∪ disk s j ∪ endWing s true j

theorem group_bounds (hs : 0 < s) (h : z ∈ group s j) :
    |z.re| ≤ 5001*s ∧ 980*s < axis j z.im ∧ axis j z.im < 1000*s := by
  rcases h with (hl|hd)|hr
  · exact ⟨(retained hs hl.1).2.1,end_height hs hl⟩
  · exact ⟨by linarith only [hs,(disk_bounds hd).1],(disk_bounds hd).2⟩
  · exact ⟨(retained hs hr.1).2.1,end_height hs hr⟩

theorem group_in (hs : 0 < s) (h : z ∈ group s true) :
    InBox s true true (-5001) 5001 980 1000 z := by
  obtain ⟨hx,hy,hz⟩ := group_bounds hs h
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  exact ⟨by simpa only [neg_mul,axis,ite_true] using hl,hr,hy.le,hz.le⟩

theorem group_away (hs : 0 < s) (h : z ∈ group s false) :
    AwayBox s true true (-5001) 5001 980 1000 z := by
  intro _ _ h₁ _
  change _ < z.im at h₁
  have hh : 980*s < -z.im := (group_bounds hs h).2.1
  linarith only [hs,h₁,hh]

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
