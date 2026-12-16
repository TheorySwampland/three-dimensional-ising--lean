module

public import UniqueCFT.Entropy.Inner.Rectangle.Side
public import UniqueCFT.Entropy.Inner.Rectangle.Opening
import Mathlib.Tactic.Linarith

/-! The opening is paid for while both original wings are still far
from it. Only afterwards is the common rectangle redistributed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ} {s e : ℝ}

theorem hole_budget (h : Fees U S pos s e) (hs : 0 < s) (P : Set ℂ) :
    Budget U S (clip U pos (hole s)) (U \ (clip U pos P ∪ clip U pos (middle s))) e := by
  rw [← clip_union,← clip_compl]
  apply h.opening
  · intro z hz
    obtain ⟨hl,hr⟩ := abs_le.mp hz.1
    obtain ⟨hb,ht⟩ := abs_le.mp hz.2.1
    exact ⟨by simpa only [neg_mul,axis,ite_true] using hl,hr,
      by simpa only [neg_mul,axis,ite_true] using hb,ht⟩
  · intro z hz x₁ x₂ y₁ y₂
    refine hz (Or.inr (mem_middle.mpr ?_))
    change _ < z.re at x₁
    change z.re < _ at x₂
    change _ < z.im at y₁
    change z.im < _ at y₂
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith

def firstGap (U : Finset ι) (pos : ι → ℂ) (S : Finset ι → ℝ) (s : ℝ) :=
  cmi S (clip U pos (panel s false \ middle s)) (clip U pos (middle s))
    (clip U pos (panel s true \ middle s))

theorem initial (h : Law U S) (hc : Fees U S pos s e) (hs : 0 < s) :
    firstGap U pos (S ∅) s ≤
      cmi (S ∅) (clip U pos (wing s false)) (clip U pos (joint s))
        (clip U pos (wing s true)) + e := by
  have hp := mono U pos (inlet hs false)
  have hq := mono U pos (inlet hs true)
  have hd := disjoint U pos (wing_disjoint s)
  have hl := h.submodular ∅ (Finset.empty_subset _)
  have hh := opening h (sub _ _ _) (sub _ _ _) (sub _ _ _) (mono U pos (hole_middle hs))
    (hd.mono hp hq) (disjoint U pos Set.disjoint_sdiff_left)
    (disjoint U pos Set.disjoint_sdiff_left) (hole_budget hc hs (panel s false \ middle s))
  refine hh.trans (add_le_add ?_ le_rfl)
  apply move_condition hl hp hq _ _ hd
  · rw [← clip_sdiff]
    exact mono U pos (joint_residual hs)
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact mono U pos (residual_cover hs)

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
