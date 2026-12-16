module

public import UniqueCFT.Lattice.Collar.Region
public import UniqueCFT.Geometry.Collar.Across
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Opening the same two radial contacts on the whole disk. Any
two exterior patches separated by the folded transverse coordinate
can be handled by these cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band.Size

open Entropy Entropy.Sweep Entropy.Sweep.Curve Set Metric Narrow

variable {s r t η u ρ δ : ℝ} {z : ℂ} {U V : Set ℂ}
    (g : Size s r t η u ρ δ)

def outer (U V : Set ℂ) : LineCut :=
  { g.plan with
    B := ball 0 r
    U := U
    V := V
    R := 24*r
    radius := by have := g.pos; positivity}

include g in
theorem band_base (hr : ‖z‖ < r) (hl : r-ρ ≤ ‖z‖) (hx : |across t u z| ≤ 2*ρ) :
    z ∈ base s r t η := by
  have hs := g.lower_radial ((sub_le_self _ g.gap_pos.le).trans hl) hx
  have hh := g.upper_radial hr
  have hn := g.offset.trans_le hl
  have ha := mul_lt_mul_of_pos_left hs g.horizontal
  have hb := mul_lt_mul_of_pos_left hh g.horizontal
  have hc := mul_lt_mul_of_pos_left hr g.horizontal
  have hd := mul_le_mul_of_nonneg_left hl g.horizontal.le
  have he := mul_le_mul_of_nonneg_left
    (show r/2 ≤ ‖z‖ by linarith only [hl,g.tiny,g.width_pos]) g.width.le
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 g.vertical.le
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 g.vertical.le
  have hf : |dir z-t| ≤ η/2 := by
    rw [dir,div_sub' hn.ne',abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
    constructor <;> linarith only [ha,hb,hc,hd,he,hv,hw,g.width_pos,g.angle_small,
      g.horizontal_coord z,mul_le_mul_of_nonneg_right g.t_le g.width_pos.le,
      mul_le_mul_of_nonneg_right g.u_le g.width_pos.le]
  change ‖z‖ < edge s r t η z
  rwa [g.full hf]

theorem outer_keep (h : AcrossDisk r t u ρ U V) (i : Bool) :
    (g.outer U V).keep i ⊆ g.plan.keep i := by
  intro z hz
  have hp : 0 < g.plan.coord i z := hz.1.2.2
  have hh : g.plan.coord i z ≤ 3*ρ/2 := hz.2
  have hx : |across t u z| < 2*ρ := by
    rw [← g.across_coord i,abs_of_pos hp]
    linarith only [hh,g.width_pos]
  have hj : z ∉ g.plan.joint := hz.1.2.1
  refine ⟨⟨.inr ?_,hj,hp⟩,hh⟩
  rcases hz.1.1 with (hu|hv)|hb
  · exact (hx.not_ge ((h.left z hu).2.2.trans (le_abs_self _))).elim
  · exact (hx.not_ge (by linarith only [(h.right z hv).2.2,neg_le_abs (across t u z)])).elim
  have hn : ‖z‖ < r := by simpa only [outer,mem_ball,dist_zero_right] using hb.1
  rw [g.pair_eq] at hj
  have hl : r-ρ < ‖z‖ :=
    lt_of_not_ge fun he => hb.2 ⟨by rwa [mem_closedBall,dist_zero_right],hj⟩
  exact ⟨g.band_base hn hl.le hx.le,hb.2⟩

theorem outer_groups (k : ℕ) (hk : k < (g.outer U V).count) :
    (g.outer U V).gate.separated ((g.outer U V).gate.group k) ((g.outer U V).gate.before k) := by
  have h : g.plan.R ≤ (g.outer U V).R := by
    change 2*r ≤ 24*r
    linarith only [g.pos]
  rcases g.separated k hk with hp|hp
  · exact .inl fun z hz hs => ⟨(hp z hz hs).1.trans h,(hp z hz hs).2⟩
  exact .inr fun z hz hs => ⟨(hp z hz hs).1.trans h,(hp z hz hs).2⟩

theorem outer_valid (h : AcrossDisk r t u ρ U V) : (g.outer U V).Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun _ hz => (g.joint_narrow hz).le,?_,?_,?_,
    g.disjoint_ends,g.outer_groups⟩
  · intro z hz
    have hn : ‖z‖ ≤ 20*r := by
      rcases hz with (hu|hv)|hb
      · exact (h.left _ hu).2.1
      · exact (h.right _ hv).2.1
      have he : ‖z‖ < r := by simpa only [outer,mem_ball,dist_zero_right] using hb.1
      linarith only [he,g.pos]
    change ‖z‖ + 2*(δ/2) ≤ 24*r
    linarith only [hn,g.tiny,g.buffer_small,g.width_pos]
  · intro z hz
    change 0 < across t u z
    linarith only [(h.left _ hz).2.2,g.width_pos]
  · intro z hz
    change across t u z < 0
    linarith only [(h.right _ hz).2.2,g.width_pos]
  · exact disjoint_left.mpr fun z hz hd => (h.left z hz).1.not_gt
      (by simpa only [outer,mem_ball,dist_zero_right] using hd)
  · exact disjoint_left.mpr fun z hz hd => (h.right z hz).1.not_gt
      (by simpa only [outer,mem_ball,dist_zero_right] using hd)
  · exact fun z hz => g.base_ball (g.valid.hole hz)
  · left
    intro z hz _
    have hn : ‖z‖ ≤ r-ρ := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    change ‖z‖ ≤ 24*r ∧ _
    refine ⟨by linarith only [hn,g.pos,g.width_pos],?_⟩
    intro w hw _
    change δ/2 ≤ dist z w
    have hs : r ≤ ‖w‖ :=
      le_of_not_gt fun he => hw (.inr (by change w ∈ ball (0:ℂ) r; rwa [mem_ball,dist_zero_right]))
    have he := dist_triangle w z 0
    rw [dist_comm w z,dist_zero_right,dist_zero_right] at he
    linarith only [hs,he,hn,g.buffer_small,g.gap_pos]
  · exact fun z hz => ⟨g.base_ball (g.joint_base hz).1,(g.joint_base hz).2⟩
  · intro z hz hx
    by_cases hj : z ∈ g.plan.joint
    · exact .inl hj
    rw [g.pair_eq] at hj
    have hn : ‖z‖ < r := by simpa only [outer,mem_ball,dist_zero_right] using hz.1
    have hl : r-ρ < ‖z‖ :=
      lt_of_not_ge fun he => hz.2 ⟨by rwa [mem_closedBall,dist_zero_right],hj⟩
    change across t u z = 0 at hx
    exact g.on_axis ⟨g.band_base hn hl.le (by rw [hx,abs_zero]; linarith only [g.width_pos]),
      hz.2⟩ hx
  · exact fun i => (g.outer_keep h i).trans (g.retained i)
  intro i
  apply Subset.trans _ (g.retained_buffer i)
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp hz
  exact mem_thickening_iff.mpr ⟨w,⟨g.outer_keep h i hw.1,hw.2⟩,hd⟩

theorem outer_regions (h : AcrossDisk r t u ρ U V)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V)) :
    (g.outer U V).gate.Regions :=
  (g.outer_valid h).regions hu hv
    (((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff (hole_curve _ _ _ _))
    (hole_curve _ _ _ _) (g.level _) (fun _ _ => pad_curve _ _ _ _ _)
    (fun _ _ _ => g.piece_curve _ g.width_pos _ _)

theorem outer_regular (h : AcrossDisk r t u ρ U V)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    {allowed : ℝ → Prop} {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop} (ha : allowed ρ)
    (he : accept (g.outer U V).gate (ball 0 r) U V) :
    RegularBridge allowed accept (ball 0 r) U V := by
  apply RegularBridge.split (g.outer U V).gate (g.outer_valid h).cuts (g.outer_valid h).opens
    g.seam (g.outer_regions h hu hv) he
  intro k _
  exact .terminal (g.axis (side k)) (rotation (g.axis (side k)) (anchor r t u ρ (side k)))
    g.width_pos ha (g.go_disk r ρ (side k)).symm Subset.rfl Subset.rfl

end UniqueCFT.Geometry.Collar.Band.Size
end
