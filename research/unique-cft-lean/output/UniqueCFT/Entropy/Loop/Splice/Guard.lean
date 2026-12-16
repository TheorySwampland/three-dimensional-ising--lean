module

public import UniqueCFT.Entropy.Splice.Guard
public import UniqueCFT.Entropy.Loop.Anchor.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A family with a fixed tangent radius at each total size. The
guard parameter and the width of the short plates are proportional
to the aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Real

def threshold : ℝ := 1 / 16777216

theorem threshold_pos : 0 < threshold := by unfold threshold; norm_num

theorem band {β : ℝ} (hb : β ∈ Ioc 0 threshold) : Band β β := by
  unfold threshold at hb
  exact ⟨hb.1,by linarith only [hb.2],by linarith only [hb.1],le_rfl⟩

theorem exists_guard {β s : ℝ} (hs : 0 < s) (hb : β ∈ Ioc 0 threshold) :
    ∃ g : Bend, g.T = s ∧ g.Opening β ∧ Guard g (s/128) (1024*β) := by
  have ha := band hb
  obtain ⟨g,hg,ht,hd,hl,_⟩ := ha.choose hs (show (1:ℝ) ∈ Icc 1 4 by norm_num)
    ⟨le_refl (lower β),le_mul_of_one_le_left (lower_pos hb.1).le one_le_two⟩
  rw [mul_one] at ht
  unfold lower at hd
  have hx : s*(β/16) ≤ g.X ∧ g.X ≤ s*β := by
    rw [g.span,ht,hg.angle]
    exact ⟨mul_le_mul_of_nonneg_left ha.sine_range.1 hs.le,
      mul_le_mul_of_nonneg_left ha.sine_range.2 hs.le⟩
  have hd' : g.d ≤ s*β/1024 := by linarith only [hd,mul_pos hs hb.1]
  let f : Bend := { g with
    d := s*β/1024
    thin := g.thin.trans hd'
    short := g.short.trans hd'
    length := by linarith only [hl,hx.2,mul_le_mul_of_nonneg_left ha.small hs.le,hs]
    narrow := by linarith only [hx.1,mul_pos hs hb.1]
    buffer := g.buffer.trans (pow_le_pow_left₀ g.radius.le hd' 2) }
  refine ⟨f,ht,⟨hb.1,hg.small,hg.angle,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · change 256*(s*β/1024) ≤ g.T*β
    rw [ht]
    linarith only [mul_pos hs hb.1]
  · exact ⟨by positivity,show s/128 ≤ g.T/8 by rw [ht]; linarith only [hs]⟩
  · exact mul_pos (by norm_num) hb.1
  · linarith only [ha.small]
  · change 8*g.X ≤ _
    linarith only [hx.2]
  · change g.X ≤ 1024*(s*β/1024)
    linarith only [hx.2]
  change 64*g.X^2 ≤ s/128*(s*β/1024)
  have hu := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ s^2*β from
    mul_nonneg (sq_nonneg _) hb.1.le)
  unfold threshold at hu
  linarith only [hu,pow_le_pow_left₀ g.wide.le hx.2 2,sq_nonneg g.X]

end UniqueCFT.Entropy.Sweep.Splice
end
