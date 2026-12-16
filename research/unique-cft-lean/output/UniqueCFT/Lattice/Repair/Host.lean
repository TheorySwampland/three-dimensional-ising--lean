module

public import UniqueCFT.Entropy.Repair.BackPlace
public import UniqueCFT.Entropy.Splice.Bent.Coordinate
public import UniqueCFT.Entropy.Loop.Splice.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixing the two physical windows before the lattice threshold is
chosen. One host contains the left wings at every total radius and
angle in the band. The right support disk has a fixed image radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc Geometry.RepairRadius
open BackPlace (Controls radius)

structure Host (ε : ℝ) (g₀ : Bend) (d : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/10^13
  total : g₀.T = 8
  guard : Guard g₀ (Geometry.RepairRadius.small (1/1000)) (bentWidth (1/1000) (10^6*ε))
  depth : 0 < d
  width : d ≤ 10^6*ε/32000
  narrow : g₀.d ≤ ε/4096
  reach : d ≤ ε/409600

variable {ε β d T : ℝ} {g₀ : Bend}

private theorem band_choice (he : 0 < ε) (hs : ε ≤ 1/10^13)
    (ht : T ∈ Icc 4 8) (hb : β ∈ Icc (ε/4) ε) :
    ∃ g : Bend, g.T = T ∧ g.Opening (4*β) ∧ g.X ≤ 1024*g.d ∧
      g.X ≤ 32*ε ∧ ε/4096 ≤ g.d ∧ g.d ≤ ε/8 ∧ 64*g.X^2 ≤ 1/4000*g.d := by
  have hv : 4*β ∈ Ioc 0 threshold :=
    ⟨by linarith only [he,hb.1],by unfold threshold; linarith only [hb.2,hs]⟩
  have hp : 0 < T := by linarith only [ht.1]
  obtain ⟨g,hg,ha,hw⟩ := exists_guard hp hv
  have hx : ε/4 ≤ g.X ∧ g.X ≤ 32*ε := by
    rw [g.span,ha.angle,hg]
    obtain ⟨hl,hu⟩ := (band hv).sine_range
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl hp.le,
        mul_le_mul_of_nonneg_right ht.1 hv.1.le,hb.1]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_right ht.2 hv.1.le,hb.2]
  have hd : ε/4096 ≤ g.d := by linarith only [hw.wide,hx.1]
  refine ⟨g,hg,ha,hw.wide,hx.2,hd,?_,?_⟩
  · have hh := ha.gap
    rw [hg] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right ht.2 hv.1.le,hb.2]
  linarith only [pow_le_pow_left₀ g.wide.le hx.2 2,hd,mul_le_mul_of_nonneg_right hs he.le,he]

theorem exists_host (he : 0 < ε) (hs : ε ≤ 1/10^13) :
    ∃ g₀ d, Host ε g₀ d := by
  obtain ⟨g,hg,_,hw,hx,_,hd,hq⟩ := band_choice (ε := ε/1024) (β := ε/1024)
    (by positivity) (by linarith only [hs]) (by norm_num : (8:ℝ) ∈ Icc 4 8)
    ⟨by linarith only [he],le_rfl⟩
  refine ⟨g,ε/409600,he,hs,hg,?_,by positivity,by linarith only [he],
    by linarith only [hd,he],le_rfl⟩
  have hp : (0:ℝ) < 1/1000 := by norm_num
  refine ⟨⟨Bent.pos hp,?_⟩,?_,?_,?_,hw,?_⟩
  · rw [hg]
    exact (Bent.small_le hp).trans (by norm_num)
  · unfold bentWidth
    positivity
  · unfold bentWidth
    linarith only [hs]
  · rw [Bent.width hp]
    linarith only [hx,he]
  exact hq.trans (mul_le_mul_of_nonneg_right (by norm_num [small]) g.radius.le)

theorem Host.choose (h : Host ε g₀ d)
    (ht : T ∈ Icc 4 8) (hb : β ∈ Icc (ε/4) ε) :
    ∃ g ρ, g.T = T ∧ Controls g β (10^6*ε) ρ ∧ g.X ≤ 1024*g.d ∧
      64*g.X^2 ≤ ρ*g.d ∧ radius g ρ = 1/2000 ∧ g₀.d ≤ g.d ∧ d ≤ g.d/100 := by
  obtain ⟨g,hg,ha,hw,_,hd,_,hq⟩ := band_choice h.positive h.small ht hb
  have hc : Controls g β (10^6*ε) (1/1000) :=
    ⟨ha,hg.symm ▸ ht,by linarith only [hb.2],by linarith only [h.small],by norm_num⟩
  obtain ⟨ρ,hr,he⟩ := exists_backRadius hc.anchor_norm
  exact ⟨g,ρ,hg,⟨ha,hc.range,hc.large,hc.small,hr⟩,hw,
    hq.trans (mul_le_mul_of_nonneg_right hr.1 g.radius.le),he,h.narrow.trans hd,
    by linarith only [h.reach,hd]⟩

end UniqueCFT.Entropy.Repair.Warp
end
