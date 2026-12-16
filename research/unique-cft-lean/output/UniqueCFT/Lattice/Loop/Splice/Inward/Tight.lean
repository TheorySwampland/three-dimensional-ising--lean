module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalDepth
public import UniqueCFT.Lattice.Loop.Splice.Inward.Trial
public import UniqueCFT.Lattice.Loop.Splice.Inward.Plan

/-!
Trim the rectangular ends outside the central half-width. The allowance
vanishes at the joins and grows linearly in the remaining transverse
distance. Neither the original condition nor the moving cut changes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Curve

variable (p : Track)

def tight (i : Bool) : Set ℂ :=
  p.flank i ∩ {z | ∀ j, Vertical.radius p j ^ 2 <
    dist z (Vertical.focus p j)^2 + p.ρ * max 0 (|z.re|-p.ρ/2)}

def tightPiece (i : Bool) (k : ℕ) := if k = 0 then p.tight i else p.finger i

def tightPlan : LineCut := {p.plan with piece := p.tightPiece}

theorem tight_sub (i : Bool) : p.tight i ⊆ p.flank i := inter_subset_left

theorem tightPiece_sub (i : Bool) (k : ℕ) : p.tightPiece i k ⊆ p.piece i k := by
  unfold tightPiece piece
  split
  · exact p.tight_sub i
  exact Subset.rfl

theorem tight_center {z : ℂ} (i : Bool) (hz : z ∈ p.flank i) (hx : |z.re| < p.ρ/2) :
    z ∈ p.tight i := by
  obtain ⟨hh,_⟩ := p.flank_pocket i hz hx
  obtain ⟨hl,hu⟩ := p.pocket_arcs hh
  refine ⟨hz,fun j => ?_⟩
  rw [max_eq_left (sub_nonpos.mpr hx.le),mul_zero,add_zero]
  apply (sq_lt_sq₀ (Vertical.radius_pos p j).le dist_nonneg).mpr
  cases j
  · exact hu
  exact (sub_lt_self p.r p.size).trans hl

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
