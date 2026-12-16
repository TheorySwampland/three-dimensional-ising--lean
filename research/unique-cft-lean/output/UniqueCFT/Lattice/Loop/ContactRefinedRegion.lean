module

public import UniqueCFT.Lattice.Loop.ContactRefine
public import UniqueCFT.Lattice.Loop.ContactTightBoundary
public import UniqueCFT.Lattice.Curve.Arm

/-!
The shorter local components are bounded open windows. Passing to
interiors at the cuts leaves all of these groups unchanged.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Narrow

variable {ρ m D L : ℝ} {o : Bool}

theorem outer_windows (hp : 0 < ρ) (m D : ℝ) (o : Bool) :
    Windows (outerBase m D ρ o) (outerPiece m D ρ o false) (outerPiece m D ρ o true) := by
  have hl : 0 ≤ ρ*3 := mul_nonneg hp.le (by norm_num)
  have hw := (Windows.arm ρ hl hl).frame (rayFrame m o) (Complex.mk 0 (D-ρ))
  cases o
  · exact hw.symm
  exact hw

theorem inner_windows (hL : L ∈ Icc (1/8:ℝ) 12) (hp : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (m : ℝ) (o : Bool) :
    Windows (innerBase m L ρ o) (tightPiece m L ρ o false) (tightPiece m L ρ o true) :=
  ⟨base_inner_open _ _ _ _,tightPiece_open _ _ _ _ _,tightPiece_open _ _ _ _ _,
    innerBase_bounded hL hp hs _,tightPiece_bounded hL hp hs _ _,tightPiece_bounded hL hp hs _ _,
    ((Reverse.inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _)).symm,
    ((Reverse.inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _)).symm,
    (Reverse.inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _)⟩

namespace Board

variable (p : Board)

theorem refined_cover (i : Bool) (k : ℕ) : CurveCover (frontier (p.refined i k)) := by
  unfold refined
  split
  · exact tightPiece_cover ⟨p.lower,p.lower_le⟩ p.pos p.tiny _ _
  rw [outerPiece,outerFrame]
  split
  · exact cover_right _ _ (mul_nonneg p.pos.le (by norm_num))
  exact cover_left _ _ (mul_nonneg p.pos.le (by norm_num))

theorem refined_regions (he : CurveCover (frontier p.E)) (hu : CurveCover (frontier p.U))
    (hv : CurveCover (frontier p.V)) : p.tightRail.gate.Regions :=
  p.tight_valid.regions hu hv (he.frontier_diff (p.hole_cover he)) (p.hole_cover he)
    (lineSegment_cover p.m) (fun k _ => p.base_regions k)
    (fun i k _ => ⟨p.refined_cover i k,(p.piece_bounded i k).subset (p.refined_sub i k)⟩)

theorem refined_windows (k : ℕ) :
    Windows (p.base k) (p.refined false k) (p.refined true k) := by
  unfold base refined
  split
  · exact inner_windows ⟨p.lower,p.lower_le⟩ p.pos p.tiny _ _
  exact outer_windows p.pos _ _ _

theorem refined_base_eq (k : ℕ) : p.tightRail.gate.inner.base k = p.base k :=
  (p.refined_windows k).base.interior_eq

theorem refined_piece_eq (i : Bool) (k : ℕ) :
    p.tightRail.gate.inner.piece i k = p.refined i k := by
  cases i
  · exact (p.refined_windows k).left.interior_eq
  exact (p.refined_windows k).right.interior_eq

theorem inner_windows (k : ℕ) : Windows (p.tightRail.gate.inner.base k)
    (p.tightRail.gate.inner.piece false k) (p.tightRail.gate.inner.piece true k) := by
  rw [p.refined_base_eq,p.refined_piece_eq,p.refined_piece_eq]
  exact p.refined_windows k

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
