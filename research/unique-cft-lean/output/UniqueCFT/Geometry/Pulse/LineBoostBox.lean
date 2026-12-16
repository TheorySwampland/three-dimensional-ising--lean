module

public import UniqueCFT.Geometry.Pulse.FlatChannel
public import UniqueCFT.Geometry.Pulse.LineBox
public import UniqueCFT.Geometry.Wedge.Boost
import Mathlib.Tactic.Linarith

/-! A boost of a finite probe in the lower band. Both null feet
stay inside the wider band, and the transverse losses are bounded
by its width independently of the probe length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

variable {p : Point} {x t L r D M : ℝ}

theorem develop_of_null_box (h₁ : -t < p.1) (h₂ : p.1 < 0)
    (h₃ : -t < p.2.2) (h₄ : p.2.2 < 0)
    (h₅ : x + t < p.2.1) (h₆ : p.2.1 < L - x - t) :
    p ∈ develop (lineBox x (-t) (L-2*x) t) := by
  have ha : p ∈ develop (above (-t)) := by
    rw [develop_above_plane]
    exact ⟨h₁,h₃⟩
  have hb : p ∈ develop (below 0) := by
    rw [develop_below_plane]
    exact ⟨h₂,h₄⟩
  have ht : |time p| ≤ t := by
    rw [time,abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  intro z hz
  have hl : -t < z.im := ha hz
  have hu : z.im < 0 := hb hz
  have he : |z.re - p.2.1| ≤ t := by
    rw [shadow,mem_closedBall,dist_eq_norm] at hz
    exact (Complex.abs_re_le_norm _).trans (hz.trans ht)
  exact ⟨by linarith only [h₅,(abs_le.mp he).1],
    by linarith only [h₆,(abs_le.mp he).2],hl,by linarith only [hu]⟩

theorem line_boost_box (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ 1) (hM : x + D/r ≤ M)
    (L : ℝ) :
    boost r '' develop (lineBox M (-D) (L-2*M) D) ⊆
      develop (lineBox x (-(D/r)) (L-2*x) (D/r)) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp (foot_mem p)
  obtain ⟨_,_,h₅,h₆⟩ := hp (otherFoot_mem p)
  change M < p.2.1 at h₁
  change p.2.1 < M + (L-2*M) at h₂
  change -D < p.2.2 at h₃
  change p.2.2 < -D + D at h₄
  change -D < p.1 at h₅
  change p.1 < -D + D at h₆
  rw [neg_add_cancel] at h₄ h₆
  have hd : D ≤ D/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hD.le hr')
  refine develop_of_null_box ?_ (div_neg_of_neg_of_pos h₆ hr) ?_
    (mul_neg_of_pos_of_neg hr h₄) (hM.trans_lt h₁) ?_
  · rw [← neg_div]
    exact div_lt_div_of_pos_right h₅ hr
  · exact (neg_le_neg hd).trans_lt (h₃.trans_le (le_mul_of_le_one_left h₄.le hr'))
  · change p.2.1 < _
    linarith only [hM,h₂]

end UniqueCFT.Geometry.Pulse
end
