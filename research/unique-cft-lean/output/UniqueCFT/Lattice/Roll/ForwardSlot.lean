module

public import UniqueCFT.Lattice.Roll.ForwardBridge
public import UniqueCFT.Lattice.Roll.ForwardCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The internal channel shrinks strictly with the aperture. The
terminal disks increase, with their only stationary point on the
unit circle, outside the inner part of the channel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Narrow Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Sweep.Curve

variable {η ρ σ s : ℝ} {o : Bool} {z : ℂ}

def tip (η : ℝ) (o : Bool) : ℂ :=
  (rotation (rayFrame (angle η o) o)).symm Complex.I

theorem tip_norm (η : ℝ) (o : Bool) : ‖tip η o‖ = 1 := by
  rw [tip,LinearIsometryEquiv.norm_map,Complex.norm_I]

theorem port_ball (η ρ : ℝ) (o : Bool) :
    port η ρ o = ball ((1-ρ) • tip η o) ρ := by
  rw [port,outerBase,outerFrame,frame_disk,tip,← map_smul]
  have he : Complex.mk 0 (1-ρ) = (1-ρ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [he]

theorem port_open (η ρ : ℝ) (o : Bool) : IsOpen (port η ρ o) := by
  rw [port_ball]
  exact isOpen_ball

theorem port_spread (hs : s ∈ Ioo 0 1) (hm : 1-σ ≤ s*(1-ρ))
    (hz : z ∈ closure (port η ρ o)) : s • z ∈ port η σ o := by
  rw [port_ball] at hz ⊢
  have hh := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  rw [mem_ball,dist_eq_norm]
  have he : s • z - (1-σ) • tip η o =
      s • (z-(1-ρ) • tip η o) + (s*(1-ρ)-(1-σ)) • tip η o := by
    rw [smul_sub,smul_smul,sub_smul (s*(1-ρ)) (1-σ)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs.1,
    abs_of_nonneg (sub_nonneg.mpr hm),tip_norm,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left hh hs.1.le,hs.2]

theorem port_inside_larger (hσ : 0 < σ) (h : ρ < σ) (hn : ‖z‖ < 1)
    (hz : z ∈ closure (port η ρ o)) : z ∈ port η σ o := by
  have hm : ‖outerFrame (angle η o) 1 ρ o z‖ ≤ ρ := by
    refine closure_minimal (s := port η ρ o) ?_ (isClosed_le
      ((frame_isometry (rayFrame (angle η o) o) (Complex.mk 0 (1-ρ))).continuous.norm)
        continuous_const) hz
    exact fun _ he => (mem_ball_zero_iff.mp he).le
  have ht := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [outerFrame_sq] at ht
  have hh := (le_abs_self _).trans_lt ((height_le_norm (angle η o) o z).trans_lt hn)
  apply (mem_outerBase hσ).mpr
  linarith only [ht,mul_pos (sub_pos.mpr h) (sub_pos.mpr hh)]

namespace Twin

theorem joint_open (η ρ : ℝ) : IsOpen (joint η ρ) :=
  (port_open _ _ _).union (port_open _ _ _)

theorem joint_curve (η ρ : ℝ) : CurveCover (frontier (joint η ρ)) := by
  rw [joint,port_ball,port_ball]
  exact Reverse.cover_union ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)

theorem hole_curve (η ρ : ℝ) : CurveCover (frontier (hole η ρ)) :=
  Reverse.cover_diff ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    (joint_curve _ _)

theorem hole_bound {a : ℝ} (ha : a ≤ ρ) :
    hole η ρ ⊆ closedBall 0 (1-a/2) :=
  (sdiff_subset.trans ball_subset_closedBall).trans
    (closedBall_subset_closedBall (by linarith only [ha] : 1-ρ/2 ≤ 1-a/2))

theorem hole_strict (η : ℝ) (hσ : 0 < σ) (h : ρ < σ) :
    closure (hole η σ) ⊆ interior (hole η ρ) := by
  have ho : closure (hole η σ) ⊆ (joint η σ)ᶜ :=
    closure_minimal (fun _ hh => hh.2) (joint_open _ _).isClosed_compl
  have hh := closure_minimal (hole_bound (η := η) (le_refl σ)) isClosed_closedBall
  apply Subset.trans _ (interior_maximal (sdiff_subset_sdiff_right
    (subset_closure (s := joint η ρ))) (isOpen_ball.sdiff isClosed_closure))
  intro z hz
  have hn := mem_closedBall_zero_iff.mp (hh hz)
  have ht : ‖z‖ < 1 := by linarith only [hσ,hn]
  refine ⟨mem_ball_zero_iff.mpr (by linarith only [hn,h]),?_⟩
  rw [joint,closure_union]
  exact fun he => ho hz (he.imp (port_inside_larger hσ h ht) (port_inside_larger hσ h ht))

end Twin
end UniqueCFT.Geometry.Roll
end
