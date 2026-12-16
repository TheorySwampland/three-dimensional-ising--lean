module

public import UniqueCFT.Lattice.Roll.ForwardCut
public import UniqueCFT.Lattice.Roll.ForwardBoundary
public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Loop.ContactReverseBoundary
public import UniqueCFT.Lattice.Curve.Regular
import Mathlib.Tactic.Linarith

/-! The opened disk ends in two standard straight contacts, both
at the same freely chosen physical radius. Boundary and support
control are retained throughout the opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Narrow Set Metric Real Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

variable {η ρ : ℝ} {U V : Set ℂ} {i o : Bool} {allowed : ℝ → Prop}
    {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} (p : Twin η ρ U V)

theorem half_sub (η ρ : ℝ) (o i : Bool) :
    halfPort η ρ o i ⊆ outerPiece (angle η o) 1 ρ o i :=
  Reverse.piece_subset (L := 1) (ρ := 0) (b := false)

theorem terminal (hρ : 0 < ρ) (ha : allowed ρ) (η : ℝ) (o : Bool) :
    Bridge allowed 1 ∅ (port η ρ o) (halfPort η ρ o false) (halfPort η ρ o true) := by
  cases o
  · apply Bridge.swap
    apply Bridge.terminal (rayFrame (angle η false) false) (Complex.mk 0 (1-ρ)) hρ ha rfl
    · simpa only [outerPiece,outerFrame,Bool.false_eq_true,ite_false,mul_comm ρ 3] using
        half_sub η ρ false true
    simpa only [outerPiece,outerFrame,ite_true,mul_comm ρ 3] using half_sub η ρ false false
  apply Bridge.terminal (rayFrame (angle η true) true) (Complex.mk 0 (1-ρ)) hρ ha rfl
  · simpa only [outerPiece,outerFrame,Bool.true_eq_false,ite_false,mul_comm ρ 3] using
      half_sub η ρ true false
  simpa only [outerPiece,outerFrame,ite_true,mul_comm ρ 3] using half_sub η ρ true true

theorem regular_terminal (hρ : 0 < ρ) (ha : allowed ρ) (η : ℝ) (o : Bool) :
    RegularBridge allowed admit (port η ρ o) (halfPort η ρ o false) (halfPort η ρ o true) := by
  cases o
  · apply RegularBridge.swap
    apply RegularBridge.terminal (rayFrame (angle η false) false) (Complex.mk 0 (1-ρ)) hρ ha rfl
    · simpa only [outerPiece,outerFrame,Bool.false_eq_true,ite_false,mul_comm ρ 3] using
        half_sub η ρ false true
    simpa only [outerPiece,outerFrame,ite_true,mul_comm ρ 3] using half_sub η ρ false false
  apply RegularBridge.terminal (rayFrame (angle η true) true) (Complex.mk 0 (1-ρ)) hρ ha rfl
  · simpa only [outerPiece,outerFrame,Bool.true_eq_false,ite_false,mul_comm ρ 3] using
      half_sub η ρ true false
  simpa only [outerPiece,outerFrame,ite_true,mul_comm ρ 3] using half_sub η ρ true true

include p

theorem seam_cover : CurveCover p.rail.gate.seam :=
  (portSeam_cover _ _ _).union (portSeam_cover _ _ _)

theorem bridge (ha : allowed ρ) :
    Bridge allowed (p.rail.gate.price 1) ∅ (ball 0 1) U V :=
  .split p.rail.gate p.valid.cuts p.valid.opens p.seam_cover
    (fun k _ => terminal p.pos ha η (ray k))

theorem size : Reverse.Size 1 (200*ρ) ρ :=
  ⟨by norm_num,p.pos.trans_le (by linarith only [p.pos]),
    by linarith only [p.tiny],p.pos,le_rfl⟩

theorem port_cover (o : Bool) :
    CurveCover (frontier (port η ρ o)) ∧ Bornology.IsBounded (port η ρ o) :=
  p.size.base_record (angle η o) o false

theorem half_cover (o i : Bool) :
    CurveCover (frontier (halfPort η ρ o i)) ∧ Bornology.IsBounded (halfPort η ρ o i) :=
  p.size.piece_record (angle η o) o false i

theorem hole_cover : CurveCover (frontier (hole η ρ)) :=
  Reverse.cover_diff ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    (Reverse.cover_union (p.port_cover false).1 (p.port_cover true).1)

theorem regions (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) :
    p.rail.gate.Regions :=
  p.valid.regions hu hv (Reverse.cover_diff disk_curve p.hole_cover) p.hole_cover
    (bent_line p.tilt) (fun k _ => p.port_cover (ray k))
    (fun i k _ => p.half_cover (ray k) i)

theorem regular (ha : allowed ρ) (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (had : admit p.rail.gate (ball 0 1) U V) :
    RegularBridge allowed admit (ball 0 1) U V :=
  .split p.rail.gate p.valid.cuts p.valid.opens p.seam_cover (p.regions hu hv) had
    (fun k _ => regular_terminal p.pos ha η (ray k))

end UniqueCFT.Geometry.Roll.Twin
end
