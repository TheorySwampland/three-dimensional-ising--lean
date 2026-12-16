module

public import UniqueCFT.Geometry.Pulse.Short.Flatten
public import UniqueCFT.Geometry.Pulse.Short.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clearance from the opposite edge and from both developed end caps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {a L C ρ s x : ℝ} {i : Rails a L} {f : Profile}

theorem Room.lower (r : Room i C ρ s x) {q : Point} (hq : q ∈ i.lower)
    {y : ℝ} (hy : |y-x| ≤ ρ/C) : i.g y + s/C ≤ cover q y := by
  change shiftRail a q ∈ region i.k at hq
  have hq' : 0 < q.1 - a := pos_of_mem hq
  let u := (a*q.2.1 + (q.1-a)*y) / ((q.1-a)+a)
  have he : (q.2.1-u)^2/(q.1-a) + (y-u)^2/a = (q.2.1-y)^2/q.1 := by
    simpa only [u, sub_add_cancel] using crossing hq' i.pos q.2.1 y
  have hu : i.k u ≤ q.2.2 + (q.2.1-u)^2/(q.1-a) := le_cover hq u
  unfold cover
  linarith only [hu,he,r.gap y hy u]

namespace Platform

variable (p : Platform i C ρ s x)

theorem reserve {y : ℝ} (hy : |y-x| ≤ width C * ρ) :
    p.roof y - i.g y < s/(2*C) := by
  have ht := (p.frame.tangent y).trans_lt
    (tangent_small p.room.constant p.room.width p.room.height hy)
  have he := p.flat (y-x) hy
  rw [sub_add_cancel] at he
  linarith only [he,(abs_lt.mp ht).1,show s/(2*C)=2*(s/(4*C)) by ring]

private theorem raised (hf : ∀ y, f y ≠ 0 → |y-x| ≤ width C * ρ)
    (hm : ∀ y, f y ≤ s/(2*C)) (y : ℝ) (h : (p.roof+f) y ≠ i.g y) :
    |y-x| ≤ ρ/C ∧ (p.roof+f) y < i.g y + s/C := by
  rw [Pi.add_apply] at h ⊢
  by_cases he : f y = 0
  · rw [he,add_zero] at h ⊢
    have ht := div_pos p.room.height (zero_lt_one.trans_le p.room.constant)
    exact ⟨p.supported y h,by linarith only [p.rise y,ht,show s/C=2*(s/(2*C)) by ring]⟩
  · have hy := hf y he
    exact ⟨hy.trans (width_small p.room.constant p.room.width),
      by linarith only [p.reserve hy,hm y,show s/C=2*(s/(2*C)) by ring]⟩

theorem inside (hf : ∀ y, f y ≠ 0 → |y-x| ≤ width C * ρ)
    (hm : ∀ y, f y ≤ s/(2*C)) :
    i.lower ∪ tails a L ⊆ region (p.roof+f) := by
  refine union_subset (interior_maximal ?_ i.open_lower) ?_
  · intro q hq
    refine ⟨pos_of_mem (i.lower_inside hq), fun y => ?_⟩
    by_cases he : (p.roof+f) y = i.g y
    · rw [he]
      exact le_cover (i.lower_inside hq) _
    obtain ⟨hy,hh⟩ := p.raised hf hm y he
    exact hh.le.trans (p.room.lower hq hy)
  · have ht : tails a L ⊆ shiftRail 0 ⁻¹' region (p.roof+f) := by
      apply develop_above (open_tailWindow a L) (fun _ hz => hz.1)
      intro z hz y
      by_cases he : (p.roof+f) y = i.g y
      · rw [he]
        exact i.cap_upper hz y
      obtain ⟨hy,hh⟩ := p.raised hf hm y he
      have hu : (p.roof+f) y - z.im < (z.re-y)^2 / z.im := by
        rw [sub_sq_comm]
        linarith only [p.room.cap y hy z hz,hh]
      have hb := (lt_div_iff₀ hz.1).mp hu
      simp only [spacelike,plane,sub_zero]
      linarith only [hb]
    exact fun q hq => by simpa only [mem_preimage,shiftRail,sub_zero] using ht hq

theorem inside_moved (hf : ∀ y, f y ≠ 0 → |y-x| ≤ width C * ρ)
    (hm : ∀ y, f y ≤ s/(2*C)) :
    p.F '' (i.lower ∪ tails a L) ⊆ region (p.h + p.move f) := by
  rw [← p.region_image]
  exact image_mono (p.inside hf hm)

end Platform
end UniqueCFT.Geometry.Pulse.Short
end
