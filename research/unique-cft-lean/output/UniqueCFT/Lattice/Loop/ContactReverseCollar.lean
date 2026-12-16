module

public import UniqueCFT.Lattice.Loop.ContactReverseRegion
import Mathlib.Tactic.Linarith

/-! A polygonal collar around the complete bridge contains a uniform
neighborhood of the support. Within the narrower part of the collar,
the exterior belongs to one of the two tangent circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse

open Set Metric Curve

variable {m L ρ r : ℝ} {o i b : Bool} {z w : ℂ}

def box (m L ρ : ℝ) (o : Bool) :=
  {z | |side m z| < 3*ρ ∧ |height m o z-L| < 5*ρ}

def collar (m L ρ r : ℝ) (o : Bool) :=
  {z ∈ box m L ρ o | 3*r/2 < |side m z| ∨
    ∀ b, radius L ρ b - r - δ r < high m L ρ o b z}

def outside (m L ρ : ℝ) (o : Bool) := (closure (whole m L ρ o))ᶜ

def hole (m L ρ r : ℝ) (o : Bool) :=
  outside m L ρ o \ (collar m L ρ r o ∪ joint m L ρ r o)

theorem high_dist (m L ρ : ℝ) (o b : Bool) (z w : ℂ) :
    |high m L ρ o b z-high m L ρ o b w| ≤ dist z w := by
  cases b
  · exact height_dist _ _ _ _
  simp only [high,ite_true,sub_sub_sub_cancel_left,abs_sub_comm (height m o w)]
  exact height_dist _ _ _ _

theorem side_change (m : ℝ) (z w : ℂ) :
    |side m z|-|side m w| ≤ dist z w :=
  (abs_sub_abs_le_abs_sub _ _).trans (side_dist m z w)

theorem whole_box (hz : z ∈ whole m L ρ o) : |side m z| < 2*ρ ∧ |height m o z-L| < 4*ρ := by
  rcases hz with (h|h)|h
  · exact ⟨(side_piece h).2,h.2.2⟩
  · exact ⟨by linarith only [h.1,abs_nonneg (side m z)],h.2.1⟩
  exact ⟨(side_piece h).2,h.2.2⟩

theorem base_open (m L ρ r : ℝ) (o b : Bool) : IsOpen (base m L ρ r o b) :=
  isOpen_ball.preimage (frame_isometry _ _).continuous

theorem base_free (hz : z ∈ base m L ρ r o b)
    (hd : ∀ w ∈ base m L ρ r o b, w ∉ whole m L ρ o) : z ∈ outside m L ρ o := by
  intro he
  obtain ⟨w,hw,hc⟩ := mem_closure_iff.mp he _ (base_open m L ρ r o b) hz
  exact hd w hw hc

namespace Size
variable (s : Size L ρ r)
include s

theorem high_pos (hz : z ∈ whole m L ρ o) (b : Bool) : 0 ≤ high m L ρ o b z := by
  have he := abs_lt.mp (whole_box hz).2
  cases b <;> simp only [high,ite_true,Bool.false_eq_true,ite_false] <;>
    linarith only [he.1,he.2,s.pos,s.range.1,s.small]

theorem thick (m : ℝ) (o : Bool) :
    thickening (δ r) (whole m L ρ o) ⊆ collar m L ρ r o := by
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  have hs : δ r < ρ := by linarith only [s.rad,s.tiny,s.thin]
  have hh := abs_lt.mp ((height_dist m o z w).trans_lt hd)
  obtain ⟨hx,hy⟩ := whole_box hw
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [side_change m z w,hd,hx,hs]
  · exact abs_lt.mpr (by constructor <;> linarith only [hh.1,hh.2,hs,
      (abs_lt.mp hy).1,(abs_lt.mp hy).2])
  by_cases h : 3*r/2 < |side m z|
  · exact Or.inl h
  have hu : |side m w| ≤ 2*r := by
    linarith only [le_of_not_gt h,side_change m w z,dist_comm z w,hd,s.tiny,s.rad]
  have hc := central hw (hu.trans (by linarith only [s.thin,s.rad] : 2*r ≤ ρ/2))
  refine Or.inr fun b => ?_
  have ha := near_arc s.rad (s.lower' b) (s.high_pos hw b) hu (inner_outside hc b).le
  linarith only [ha,(abs_lt.mp ((high_dist m L ρ o b z w).trans_lt hd)).1]

theorem near_outside (hz : z ∈ outside m L ρ o) (hc : z ∈ collar m L ρ r o)
    (hx : |side m z| ≤ 3*r/2) :
    ∃ b, side m z ^ 2 + high m L ρ o b z ^ 2 ≤ radius L ρ b ^ 2 ∧
      radius L ρ b - r - δ r < high m L ρ o b z := by
  have hp := hc.2.resolve_left hx.not_gt
  by_contra! h
  have h₁ : L^2 < side m z ^ 2 + height m o z ^ 2 :=
    lt_of_not_ge fun hn => (hp false).not_ge (h false hn)
  have h₂ : (10*ρ)^2 < side m z ^ 2 + (L+12*ρ-height m o z)^2 :=
    lt_of_not_ge fun hn => (hp true).not_ge (h true hn)
  rw [sub_sq_comm] at h₂
  apply hz
  apply subset_closure
  refine inner_whole ⟨?_,?_,h₁,h₂⟩
  · linarith only [s.thin,s.rad,hx]
  have h₃ : L-r-δ r < height m o z := hp false
  have h₄ : 10*ρ-r-δ r < L+12*ρ-height m o z := hp true
  exact abs_lt.mpr (by constructor <;> linarith only [h₃,h₄,s.thin,s.rad,s.tiny])

theorem base_box (hz : z ∈ base m L ρ r o b) : z ∈ box m L ρ o := by
  obtain ⟨hx,hy⟩ := base_bound hz
  refine ⟨by linarith only [hx,s.thin,s.rad],?_⟩
  cases b <;> simp only [high,radius,ite_true,Bool.false_eq_true,ite_false] at hy <;>
    exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp hy).1,(abs_lt.mp hy).2,s.rad,s.thin])

theorem whole_in (hz : z ∈ whole m L ρ o) : z ∈ box m L ρ o := by
  obtain ⟨hx,hy⟩ := whole_box hz
  exact ⟨by linarith only [hx,s.pos],by linarith only [hy,s.pos]⟩

theorem bound (hz : z ∈ box m L ρ o) : ‖z‖+2*δ r ≤ 20 := by
  have hx : |side m z| ≤ 1 := by linarith only [hz.1,s.small]
  have hy : |height m o z| ≤ 13 := abs_le.mpr (by constructor <;>
    linarith only [(abs_lt.mp hz.2).1,(abs_lt.mp hz.2).2,s.range.1,s.range.2,s.small])
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs ht
  have hu : ‖z‖ ≤ 14 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 14),← height_sq m o]
    linarith only [hs,ht]
  linarith only [hu,s.tiny,s.thin,s.small]

theorem deep (hz : z ∈ closure (whole m L ρ o)) (hw : w ∈ hole m L ρ r o) :
    δ r ≤ dist z w := by
  by_contra! hd
  have he := mem_thickening_iff.mpr ⟨z,hz,(dist_comm w z).trans_lt hd⟩
  rw [thickening_closure] at he
  exact hw.2 (Or.inl (s.thick m o he))

theorem joint_inside (hz : z ∈ joint m L ρ r o) :
    z ∈ outside m L ρ o \ hole m L ρ r o := by
  refine ⟨?_,fun he => he.2 (Or.inr hz)⟩
  rcases hz with hz|hz <;> exact base_free hz fun _ h => s.base_outside h

end Size
end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse
end
