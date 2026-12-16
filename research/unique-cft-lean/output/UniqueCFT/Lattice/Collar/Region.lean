module

public import UniqueCFT.Lattice.Collar.Group
public import UniqueCFT.Lattice.Curve.ArmCover
public import UniqueCFT.Lattice.Loop.ContactRegion
public import UniqueCFT.Lattice.Curve.Regular
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! The level lines governing the two cuts are a pair of straight
segments after folding. Together with the two contact rims this
suffices for all seam removals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric Narrow Bornology

variable {s r t η u ρ δ : ℝ}

theorem Sector.level (g : Sector t u) (R c : ℝ) :
    CurveCover {z | across t u z = c ∧ ‖z‖ ≤ R} := by
  let f (j : Bool) (x : ℝ) := (rotation (g.axis j)).symm (((-c:ℝ):ℂ) + x*Complex.I)
  have hc (j : Bool) : ContDiff ℝ 1 (f j) :=
    (rotation (g.axis j)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hk (j : Bool) := CurveCover.smooth (neg_le_self (abs_nonneg R)) (hc j).contDiffOn
  refine ((hk false).union (hk true)).mono ?_
  intro z hz
  obtain ⟨j,hj⟩ := choose_face z
  let w := rotation (g.axis j) z
  have hw : w.re = -c := by
    have he := g.go_re 0 0 hj
    simpa only [Sector.go,frame,anchor,station,sub_self,mul_zero,neg_zero,ite_self,
      show Complex.mk 0 0 = (0:ℂ) from rfl,map_zero,sub_zero,hz.1] using he
  have hi : |w.im| ≤ |R| := (Complex.abs_im_le_norm w).trans
    ((((rotation (g.axis j)).norm_map z).trans_le hz.2).trans (le_abs_self _))
  have hh : z ∈ f j '' Icc (-|R|) |R| := by
    refine ⟨w.im,abs_le.mp hi,?_⟩
    unfold f
    rw [← hw,Complex.re_add_im]
    exact (rotation (g.axis j)).symm_apply_apply z
  cases j
  · exact .inl hh
  exact .inr hh

theorem pad_curve (r t u ρ : ℝ) (j : Bool) :
    CurveCover (frontier (pad r t u ρ j)) ∧ IsBounded (pad r t u ρ j) :=
  ⟨(CurveCover.sphere _ _).mono frontier_ball_subset_sphere,isBounded_ball⟩

theorem hole_curve (r t u ρ : ℝ) : CurveCover (frontier (hole r t u ρ)) := by
  apply CurveCover.frontier_diff
    ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere)
  exact ((pad_curve r t u ρ false).1.union (pad_curve r t u ρ true).1).mono
    ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))

theorem Sector.piece_curve (g : Sector t u) (r : ℝ) (hp : 0 < ρ) (i j : Bool) :
    CurveCover (frontier (g.piece r ρ i j)) ∧ IsBounded (g.piece r ρ i j) := by
  have he : 0 ≤ 3*ρ := by linarith only [hp]
  cases i
  · exact ⟨cover_left _ _ he,(frame_window _ _ (window_openWing _ _ _)).bounded⟩
  exact ⟨cover_right _ _ he,(frame_window _ _ (window_openWing _ _ _)).bounded⟩

theorem Size.regions (g : Size s r t η u ρ δ) : g.plan.gate.Regions :=
  g.valid.regions (g.wing_curve false) (g.wing_curve true)
    (g.base_curve.frontier_diff (hole_curve _ _ _ _)) (hole_curve _ _ _ _)
    (g.level _) (fun _ _ => pad_curve _ _ _ _ _) (fun _ _ _ => g.piece_curve _ g.width_pos _ _)

theorem Size.regular (g : Size s r t η u ρ δ) {allowed : ℝ → Prop}
    {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} (ha : allowed ρ)
    (he : accept g.plan.gate (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true)) :
    RegularBridge allowed accept (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true) := by
  apply RegularBridge.split g.plan.gate g.valid.cuts g.valid.opens g.seam g.regions he
  intro k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos ha (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

end UniqueCFT.Geometry.Collar.Band
end
