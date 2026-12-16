module

public import UniqueCFT.Entropy.Splice.Inward.Contract
public import UniqueCFT.Lattice.Loop.Splice.Inward.Panel
import Mathlib.Tactic.Linarith

/-! Simultaneous dilation of both long corners into slightly larger
trials, including the closure of the true support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor

variable (p : Track) {k L : ℝ}

theorem lift_hull (i : Bool) (hk : 1 < k) (hL : k*p.L+3*p.r*(k-1) < L) (z : ℂ)
    (hz : z ∈ closure (hull p.r p.b p.s p.d p.L i)) :
    lift p.r p.b k z ∈ hull p.r p.b p.s p.d L i := by
  have hd : dist z (pole p.r) ≤ p.L :=
    closure_ball_subset_closedBall (closure_mono sdiff_subset hz)
  refine ⟨mem_ball.mpr ((p.lift_distance hk hd).trans_lt hL),p.cavity_escape hk ?_⟩
  apply closure_minimal _ (open_innerCavity p.r p.b p.s p.d i).isClosed_compl hz
  exact fun _ hw h => hw.2 (cavity_inside _ _ _ _ _ h)

theorem lift_panel (i : Bool) (hk : 1 < k) (hL : k*p.L+3*p.r*(k-1) < L) (z : ℂ)
    (hz : z ∈ closure (panel p.r p.b p.s p.d p.L i)) :
    lift p.r p.b k z ∈ interior (closure (panel p.r p.b p.s p.d L i)) := by
  have hu : 4*p.r ≤ L := by
    have hp : 0 < p.L := by linarith only [p.outer,p.rad]
    linarith only [p.outer,hL,mul_pos p.rad (sub_pos.mpr hk),le_mul_of_one_le_left hp.le hk.le]
  exact (p.withLength L hu).hull_inside i
    (p.lift_hull i hk hL z (closure_mono (p.panel_hull i) hz))

theorem lift_support (hk : 1 < k) (hL : k*p.L+3*p.r*(k-1) < L) (z : ℂ)
    (hz : z ∈ closure (p.center ∪ p.addition false ∪ p.addition true)) :
    lift p.r p.b k z ∈ interior (closure
      (ground p.r p.b p.s p.d L ∪ right p.r p.b p.s p.d ∪ left p.r p.b p.s p.d L)) :=
  p.lift_panel true hk hL z hz

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
