module

public import UniqueCFT.Lattice.Loop.ContactMark
public import UniqueCFT.Lattice.Loop.ContactReverse
public import UniqueCFT.Lattice.Curve.ArmCover

/-!
A two-round cut for every increment in the measured loop. The same
two terminal radii and price apply to all nine contacts. For recovering
the limiting charge we keep the two sets of actual gate data visible.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Narrow Bornology

variable {allowed : ℝ → Prop} {admit : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    {m D ρ r : ℝ} {o : Bool}

theorem outer_bridge (hp : 0 < ρ) (ha : allowed ρ) :
    Bridge allowed 1 ∅ (outerBase m D ρ o)
      (outerPiece m D ρ o false) (outerPiece m D ρ o true) := by
  cases o
  · apply Bridge.swap
    apply Bridge.terminal (rayFrame m false) (Complex.mk 0 (D-ρ)) hp ha rfl
    · simp only [outerPiece,outerFrame,Bool.false_eq_true,ite_false,mul_comm ρ (3:ℝ)]
      exact Subset.rfl
    simp only [outerPiece,outerFrame,ite_true,mul_comm ρ (3:ℝ)]
    exact Subset.rfl
  apply Bridge.terminal (rayFrame m true) (Complex.mk 0 (D-ρ)) hp ha rfl
  · simp only [outerPiece,outerFrame,Bool.true_eq_false,ite_false,mul_comm ρ (3:ℝ)]
    exact Subset.rfl
  simp only [outerPiece,outerFrame,ite_true,mul_comm ρ (3:ℝ)]
  exact Subset.rfl

theorem outer_regular (hp : 0 < ρ) (ha : allowed ρ) :
    RegularBridge allowed admit (outerBase m D ρ o)
      (outerPiece m D ρ o false) (outerPiece m D ρ o true) := by
  cases o
  · apply RegularBridge.swap
    apply RegularBridge.terminal (rayFrame m false) (Complex.mk 0 (D-ρ)) hp ha rfl
    · simp only [outerPiece,outerFrame,Bool.false_eq_true,ite_false,mul_comm ρ (3:ℝ)]
      exact Subset.rfl
    simp only [outerPiece,outerFrame,ite_true,mul_comm ρ (3:ℝ)]
    exact Subset.rfl
  apply RegularBridge.terminal (rayFrame m true) (Complex.mk 0 (D-ρ)) hp ha rfl
  · simp only [outerPiece,outerFrame,Bool.true_eq_false,ite_false,mul_comm ρ (3:ℝ)]
    exact Subset.rfl
  simp only [outerPiece,outerFrame,ite_true,mul_comm ρ (3:ℝ)]
  exact Subset.rfl

namespace Board

variable (p : Board)

theorem bridge (hr : 0 < r) (ht : 200*r ≤ p.ρ) (ha : allowed p.ρ) (hb : allowed r) :
    Bridge allowed (gatePrice p.ρ r) ∅ p.E p.U p.V := by
  refine Bridge.weaken (Bridge.split p.rail.gate p.cuts p.opens p.seam ?_)
    (gatePrice_le _ rfl rfl p.count_le)
  intro k _
  change Bridge allowed (portPrice r) ∅ (p.base k) (p.piece false k) (p.piece true k)
  unfold base piece
  split
  · exact inner_bridge ⟨p.lower,p.lower_le⟩ p.pos p.tiny hr ht hb _
  exact (outer_bridge p.pos ha).weaken (portPrice_one r)

theorem piece_cover (i : Bool) (k : ℕ) : CurveCover (frontier (p.piece i k)) := by
  unfold piece
  split
  · exact innerPiece_cover ⟨p.lower,p.lower_le⟩ p.pos p.tiny _ _
  rw [outerPiece,outerFrame]
  split
  · exact cover_right _ _ (mul_nonneg p.pos.le (by norm_num))
  exact cover_left _ _ (mul_nonneg p.pos.le (by norm_num))

theorem regions (he : CurveCover (frontier p.E)) (hu : CurveCover (frontier p.U))
    (hv : CurveCover (frontier p.V)) : p.rail.gate.Regions :=
  p.valid.regions hu hv (he.frontier_diff (p.hole_cover he)) (p.hole_cover he)
    (lineSegment_cover p.m) (fun k _ => p.base_regions k)
    (fun i k _ => ⟨p.piece_cover i k,p.piece_bounded i k⟩)

theorem regular (s : Reverse.Size p.L p.ρ r) (ha : allowed p.ρ) (hb : allowed r)
    (he : CurveCover (frontier p.E)) (hu : CurveCover (frontier p.U))
    (hv : CurveCover (frontier p.V))
    (h₁ : admit p.rail.gate p.E p.U p.V)
    (h₂ : ∀ o, p.active o → admit (s.line p.m o).gate (Reverse.outside p.m p.L p.ρ o)
      (innerPiece p.m p.L p.ρ o false) (innerPiece p.m p.L p.ρ o true)) :
    RegularBridge allowed admit p.E p.U p.V := by
  refine .split p.rail.gate p.cuts p.opens p.seam (p.regions he hu hv) h₁ ?_
  intro k hk
  change RegularBridge allowed admit (p.base k) (p.piece false k) (p.piece true k)
  unfold base piece
  split
  · exact inner_regular s hb _ (h₂ _ (p.active_ray hk))
  exact outer_regular p.pos ha

end Board

theorem track_bridges : TrackBridges := by
  intro allowed m d r ρ ρ₂ both A B U V h hf ht hu hv h₁ h₂ hp hs hr hh ha hb
  exact (trackBoard h hf ht hu hv h₁ h₂ hp hs).bridge hr hh ha hb

end UniqueCFT.Entropy.Sweep.ArcLoop
end
