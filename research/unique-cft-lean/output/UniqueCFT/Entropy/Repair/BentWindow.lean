module

public import UniqueCFT.Entropy.Repair.Bent
import Mathlib.Tactic.Linarith

/-! The three windows of the bent sweep and the rigid change of frame
at its second contact. The uniform radius is independent of the aperture
and of the reserve chosen at the second contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Geometry.RepairArc
open BackPlace (anchor)

variable {g : Bend} {β b ρ N : ℝ} {z : ℂ} {A B V : Set ℂ} {S : Finset Site → ℝ}

theorem patch_window (g : Bend) : Window (BackPlace.patch g) :=
  (window_ball _ _).inter (window_ball _ _)

theorem active_window (g : Bend) : Window (active g) :=
  Splice.Bent.image_window (g.window_active.sdiff (Splice.flip_window g (patch_window g)))
    (fun _ hz => hz.1.1.2.2)

theorem first_window (g : Bend) : Window (first g) :=
  Splice.Bent.filled_window g _

theorem active_bound (g : Bend) : active g ⊆ ball 0 4 := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_ball_zero_iff.mpr ((Splice.Bent.size hz.1.1.2.2).trans_lt (by norm_num))

theorem first_bound (g : Bend) : first g ⊆ ball 0 4 := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_ball_zero_iff.mpr
    ((Splice.Bent.size (Splice.Bent.below_filled g _ z hz)).trans_lt (by norm_num))

theorem last_height_le (h : BackPlace.Controls g β b ρ)
    (hz : z ∈ g.flip (g.filled ρ ∪ BackPlace.patch g)) : z.im ≤ 1 := by
  have he : z.im = (anchor g).im - (g.rev z).im := by
    rw [← Complex.sub_im,anchor_sub,Layout.rev_rev]
  have hb (hh : g.rev z ∈ g.box) : z.im ≤ 1 := by
    linarith only [he,BackPlace.anchor_im g,hh.2.2.1,h.depth,h.angle_small]
  change g.rev z ∈ g.filled ρ ∪ BackPlace.patch g at hz
  rcases hz with (hz|hz)|hz
  · exact hb hz.1
  · linarith only [he,BackPlace.anchor_im g,(pole_below hz).2.1,h.reserve.2]
  exact hb (BackPlace.patch_box g hz)

theorem last_bound (h : BackPlace.Controls g β b ρ) : last g ρ ⊆ ball 0 4 := by
  rintro _ ⟨z,hz,rfl⟩
  have hy := last_height_le h hz
  have hd := divisor_ne (show z.im < 3 by linarith only [hy])
  apply mem_ball_zero_iff.mpr
  refine lt_of_le_of_lt ?_ (by norm_num : (3:ℝ) < 4)
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
  rw [← mul_le_mul_iff_left₀ (Splice.Bent.weight_pos hd),Splice.Bent.square hd,
    Splice.Bent.weight_formula]
  linarith only [hy]

theorem last_window (h : BackPlace.Controls g β b ρ) : Window (last g ρ) := by
  let U := g.flip (g.filled ρ ∪ BackPlace.patch g)
  have hu : Window U := Splice.flip_window g ((g.window_filled ρ).union (patch_window g))
  have he : last g ρ = unbend ⁻¹' U ∩ {w | bend (unbend w) = w} := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hi := Splice.Bent.inverse_left
        (divisor_ne (show z.im < 3 by linarith only [last_height_le h hz]))
      exact ⟨show unbend (bend z) ∈ U from hi.symm ▸ hz,congrArg bend hi⟩
    exact fun hw => ⟨_,hw.1,hw.2⟩
  refine ⟨?_,isBounded_ball.subset (last_bound h)⟩
  rw [he]
  exact (hu.measurable.preimage Splice.Bent.measurable_unbend).inter
    (measurableSet_eq_fun (Splice.Bent.measurable_bend.comp Splice.Bent.measurable_unbend)
      measurable_id)

theorem back_frame (q : ℂ) (A : Set ℂ) :
    back q '' A = Curve.frame (spin q)⁻¹ (-bend q) ⁻¹' A := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_preimage,Curve.frame,rotation_apply,back,← mul_assoc,← Circle.coe_mul,
      inv_mul_cancel,Circle.coe_one,one_mul,sub_neg_eq_add,sub_add_cancel]
    exact hz
  intro hw
  refine ⟨_,hw,?_⟩
  rw [back,Curve.frame,sub_neg_eq_add,add_sub_cancel_right,rotation_apply,
    ← mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]

theorem back_window (q : ℂ) (ha : Window A) : Window (back q '' A) := by
  rw [back_frame]
  exact Curve.frame_window _ _ ha

theorem reading_back (hs : TranslationInvariant S) (hn : 0 < N) (q : ℂ)
    (hb : Window B) (ha : Window A) (hv : Window V) :
    Curve.reading S N B A V =
      Curve.reading S N (back q '' B) (back q '' A) (back q '' V) := by
  rw [back_frame,back_frame,back_frame]
  exact (Curve.reading_frame hs hn _ _ hb ha hv).symm

theorem last_reading (h : BackPlace.Controls g β b ρ) (hs : TranslationInvariant S)
    (hn : 0 < N) (hv : Window V) :
    Curve.reading S N (last g ρ) (active g) V =
      Curve.reading S N (BackPlace.plate g ρ) (BackPlace.active g) (back (anchor g) '' V) := by
  rw [reading_back hs hn (anchor g) (last_window h) (active_window g) hv,last_back,active_back]

end UniqueCFT.Entropy.Repair.Warp
end
