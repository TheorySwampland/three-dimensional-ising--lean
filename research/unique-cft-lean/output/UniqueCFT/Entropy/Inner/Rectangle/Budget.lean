module

public import UniqueCFT.Entropy.Inner.Rectangle.Rim
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Data

/-! The buffered rectangles pay for all the prescribed measurements
and both discarded portions of the wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ} {s e : ℝ}

namespace Fees

variable (h : Fees U S pos s e) (hs : 0 < s)
include h hs

theorem guard_budget (i : Bool) :
    Budget U S (clip U pos (guard s i))
      (clip U pos (wing s (!i)) ∪ clip U pos (joint s)) e := by
  rw [← clip_union]
  exact h.guards i _ _ (fun _ => guard_in) (fun _ => guard_away hs)

theorem cut_budget (i j : Bool) :
    Budget U S (clip U pos (band s i j))
      (U \ (clip U pos (guard s i) ∪ clip U pos (wing s i))) e := by
  rw [← clip_union,← clip_compl]
  exact h.cuts i j _ _ (fun _ => band_in) (fun _ => band_away hs)

theorem far_budget (i : Bool) :
    Budget U S (clip U pos (wing s i) \ clip U pos (keep s i))
      ((clip U pos (keep s i) \ (clip U pos (band s i true) ∪ clip U pos (band s i false))) ∪
        clip U pos (wing s (!i)) ∪ clip U pos (joint s)) e := by
  simp only [← clip_union,← clip_sdiff]
  exact h.far i _ _ (fun _ => far_in) (fun _ => far_away hs)

theorem split_budget :
    Budget U S
      (clip U pos (endWing s false true) ∪ clip U pos (disk s true) ∪
        clip U pos (endWing s true true))
      (clip U pos (endWing s false false) ∪ clip U pos (disk s false) ∪
        clip U pos (endWing s true false)) e := by
  simp only [← clip_union]
  exact h.split (group s true) (group s false) (fun _ => group_in hs) (fun _ => group_away hs)

theorem conditional :
    ConditionalCut U S (clip U pos (wing s false)) (clip U pos (wing s true))
      (clip U pos (joint s)) (clip U pos (keep s false)) (clip U pos (keep s true))
      (clip U pos (guard s false)) (clip U pos (guard s true))
      (fun j => clip U pos (band s false j)) (fun j => clip U pos (band s true j)) e := by
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,disjoint _ _ (wing_disjoint _),
    disjoint _ _ (wing_joint _ _),disjoint _ _ (wing_joint _ _),?_,?_,
    disjoint _ _ (guard_disjoint hs),mono _ _ (fun _ hz => hz.1),mono _ _ (fun _ hz => hz.1),
    fun _ => mono _ _ (band_keep _ _ _),fun _ => mono _ _ (band_keep _ _ _),
    h.guard_budget hs false,h.guard_budget hs true,h.cut_budget hs false,h.cut_budget hs true,
    h.far_budget hs false,h.far_budget hs true⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (guard_exterior hs false)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (guard_exterior hs true)

end Fees

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
