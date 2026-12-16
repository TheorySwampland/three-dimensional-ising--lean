module

public import UniqueCFT.Entropy.Loop.Anchor.Joint
public import UniqueCFT.Entropy.Loop.Anchor.Sector
import Mathlib.Tactic.Linarith

/-! The region actually swept on the quarter-loop has the same
moving front as the reference throughout the retained window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry ArcLoop

variable {g : Bend} {r R β N ψ : ℝ}

def cap (g : Bend) (N R r ψ : ℝ) :=
  g.localAt (N*r) ⁻¹' Repair.upperSide N R r ψ

theorem Opening.cap (h : g.Opening β) (hr : 0 < r)
    (he : g.T = N*R+N*r) (hi : N*r ∈ g.interval) (hψ : ψ ∈ Icc (π/4) (π/2)) :
    g.Common (N*r) (g.cap N R r ψ) := by
  refine ⟨(Repair.measurable_upperSide _ _ _ _).preimage (g.measurable_localAt _),?_⟩
  intro z hz ha
  let w := g.localAt (N*r) z
  have hu : g.T-N*r = N*R := by rw [he,add_sub_cancel_right]
  have hx : 0 < N*R := hu ▸ g.positive (g.opposite hi)
  have hy := g.positive hi
  have hw : |w.im| < N*R := hu ▸ second_height hi hz
  rw [Bend.cap,mem_preimage,radial_test hr]
  rcases ha.1.lt_or_gt with hp|hp
  · have hl : w.re < 0 := by
      unfold w
      rw [g.local_pivot]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) g.sine
    rw [g.front_left hp.le,← g.local_dist]
    constructor
    · rintro ⟨t,ht,hv⟩
      exact (radial_left hx hy hl (abs_lt.mp hw).2
        ⟨ht.1,ht.2.trans (hψ.2.trans (half_le_self pi_pos.le))⟩).trans_lt hv
    intro hm
    exact ⟨0,⟨le_rfl,(by linarith only [pi_pos,hψ.1])⟩,by rw [neg_zero,radial_zero]; exact hm⟩
  have hl : 0 < w.re := by
    unfold w
    rw [g.local_pivot]
    exact mul_pos (sub_pos.mpr hp) g.sine
  have hv : w.re ≤ N*R-w.im := by
    have h₁ : w.re < g.T/16 := (abs_lt.mp (h.horizontal hi hz)).2
    have h₂ : w.im ≤ 10*g.d := (abs_le.mp (g.local_height hz hi)).2
    linarith only [h₁,h₂,hi.2,he,g.radius,g.narrow,g.flat]
  have hk : w.re-w.im < 2*(N*r) := by
    have h₁ : w.re < g.T/16 := (abs_lt.mp (h.horizontal hi hz)).2
    have h₂ : - (10*g.d) ≤ w.im := (abs_le.mp (g.local_height hz hi)).1
    linarith only [h₁,h₂,hi.1,g.radius,g.narrow,g.flat]
  have he' : dist (-w) (pole (N*R)) = dist (g.rev z) (pole (g.T-N*r)) := by
    simpa only [hu,w] using g.second_dist (N*r) z
  rw [radial_right hx hy hl hv hk hψ.1,g.front_right hp]
  change N*R < dist (-w) (pole (N*R)) ↔ _
  rw [he',← hu]
  exact ⟨le_of_lt,fun hh => hh.lt_of_ne ha.2.2.symm⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
