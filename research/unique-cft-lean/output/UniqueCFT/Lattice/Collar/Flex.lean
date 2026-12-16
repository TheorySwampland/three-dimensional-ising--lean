module

public import UniqueCFT.Lattice.Collar.FlexBand
import UniqueCFT.Lattice.Planar.SeamLimit

/-! Aperture choice for both the tapered annulus and the full disk.
The terminal groups remain the original disk contacts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric Narrow

variable {s r t η u ρ δ a b : ℝ} {U V : Set ℂ}
    {allowed : ℝ → Prop} {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (g : Size s r t η u ρ δ)

theorem flex_valid (h : g.plan.Bend a b) : (g.plan.flex h).Valid := by
  apply g.valid.flex
  · intro i
    rw [LineCut.flex_keep]
    exact fun _ hz => g.wide_retained hz.1 (hz.2.trans h.high)
  intro i z hz
  rw [LineCut.flex_cut] at hz
  obtain ⟨w,⟨hw,hl,hu⟩,hd⟩ := mem_thickening_iff.mp hz
  exact g.wide_buffer hw (h.low.trans hl) (hu.trans h.high) hd

theorem flex_regions (h : g.plan.Bend a b) : (g.plan.flex h).gate.Regions :=
  (g.flex_valid h).regions (g.wing_curve false) (g.wing_curve true)
    (g.base_curve.frontier_diff (hole_curve _ _ _ _)) (hole_curve _ _ _ _)
    (h.level (g.level _)) (fun _ _ => pad_curve _ _ _ _ _) (fun _ _ _ => g.piece_curve _ g.width_pos _ _)

theorem flex_regular (h : g.plan.Bend a b) (ha : allowed ρ)
    (he : accept (g.plan.flex h).gate (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true)) :
    RegularBridge allowed accept (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true) := by
  apply RegularBridge.split (g.plan.flex h).gate (g.flex_valid h).cuts (g.flex_valid h).opens
    g.seam (g.flex_regions h) he
  intro k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos ha (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

theorem outer_flex_valid (d : AcrossDisk r t u ρ U V) (h : (g.outer U V).Bend a b) :
    ((g.outer U V).flex h).Valid := by
  apply (g.outer_valid d).flex
  · intro i
    rw [LineCut.flex_keep]
    exact fun _ hz => g.wide_retained (g.outer_wide d hz.1 (hz.2.trans h.high))
      (hz.2.trans h.high)
  intro i z hz
  rw [LineCut.flex_cut] at hz
  obtain ⟨w,⟨hw,hl,hu⟩,hd⟩ := mem_thickening_iff.mp hz
  exact g.wide_buffer (g.outer_wide d hw (hu.trans h.high)) (h.low.trans hl) (hu.trans h.high) hd

theorem outer_flex_regions (d : AcrossDisk r t u ρ U V) (h : (g.outer U V).Bend a b)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) :
    ((g.outer U V).flex h).gate.Regions :=
  (g.outer_flex_valid d h).regions hu hv
    (((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff (hole_curve _ _ _ _))
    (hole_curve _ _ _ _) (h.level (g.level _)) (fun _ _ => pad_curve _ _ _ _ _)
    (fun _ _ _ => g.piece_curve _ g.width_pos _ _)

theorem outer_flex_regular (d : AcrossDisk r t u ρ U V) (h : (g.outer U V).Bend a b)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (ha : allowed ρ) (he : accept ((g.outer U V).flex h).gate (ball 0 r) U V) :
    RegularBridge allowed accept (ball 0 r) U V := by
  apply RegularBridge.split ((g.outer U V).flex h).gate
    (g.outer_flex_valid d h).cuts (g.outer_flex_valid d h).opens
    g.seam (g.outer_flex_regions d h hu hv) he
  intro k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos ha (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

end UniqueCFT.Geometry.Collar.Band.Size
end
