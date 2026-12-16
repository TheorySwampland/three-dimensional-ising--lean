module

public import UniqueCFT.Geometry.Repair.BackBound
public import UniqueCFT.Entropy.Loop.Anchor.Clock
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact image of a tangent disk under the second-anchor transform.
The inverse fraction is used only inside the image disk, where its
denominator cannot vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Metric Entropy.Sweep.Anchor

variable {q z : ℂ} {ρ : ℝ}

theorem back_edge (hr : 0 < ρ) :
    z ∈ ball (pole ρ) ρ ↔ edge ρ z < 0 := by
  rw [mem_ball,edge_dist,sub_neg,← sq_lt_sq₀ dist_nonneg hr.le]
  rfl

theorem back_norm (hr : 0 < ρ) (hz : z ∈ ball (pole ρ) ρ) : ‖z‖ < 2*ρ := by
  have he : ‖pole ρ‖ = ρ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply,pole]
    dsimp only
    ring
  have hd := mem_ball.mp hz
  rw [dist_eq_norm] at hd
  exact (norm_le_norm_sub_add z (pole ρ)).trans_lt (by linarith only [hd,he])

theorem back_ball_iff (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10)
    (hz : (q-z).im < 3) :
    back q (bend (q-z)) ∈ ball (pole (backRadius q ρ)) (backRadius q ρ) ↔
      z ∈ ball (pole ρ) ρ := by
  rw [back_edge (backRadius_pos hq hr hs),back_edge hr]
  exact back_inside hq hr hs hz

private theorem lower_of_mem (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10)
    (hz : z ∈ ball (pole ρ) ρ) : (q-z).im < 3 :=
  (Complex.im_le_norm _).trans_lt ((norm_sub_le q z).trans_lt
    (by linarith only [hq,hs,back_norm hr hz]))

theorem back_ball_of_small (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10) :
    back q '' (bend '' ((fun z => q-z) '' ball (pole ρ) ρ)) =
      ball (pole (backRadius q ρ)) (backRadius q ρ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    exact (back_ball_iff hq hr hs (lower_of_mem hq hr hs hz)).mpr hz
  intro w hw
  let D := backScale q
  let c := backCoeff q
  have hd : 0 < D := backScale_pos hq
  have hn : ‖w‖ < 1 := by
    have hu := (backRadius_bounds hq hr hs).2
    linarith only [back_norm (backRadius_pos hq hr hs) hw,hu,hs]
  have hp : 1-c*w ≠ 0 := by
    have hc : ‖c*w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg w)
        ((backCoeff_bound hq).trans (by norm_num))).trans_lt hn
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at hc
    exact lt_irrefl _ hc
  let z := (D:ℂ)*w/(1-c*w)
  have h : Relates D c z w := by
    have he : z * (1-c*w) = (D:ℂ)*w := div_mul_cancel₀ _ hp
    unfold Relates
    linear_combination -he
  have he : 0 < D+2*ρ*c.im :=
    lt_of_lt_of_le (by norm_num) (back_denom hq hr.le hs).1
  have hz : z ∈ ball (pole ρ) ρ :=
    (back_edge hr).mpr ((h.inside hd he).mp ((back_edge (backRadius_pos hq hr hs)).mp hw))
  have hh : Relates D c z (back q (bend (q-z))) :=
    back_relates ((Complex.im_le_norm q).trans_lt (hq.trans_lt (by norm_num)))
      (lower_of_mem hq hr hs hz)
  have hh' : back q (bend (q-z)) = w :=
    mul_right_cancel₀ (h.regular hd)
      (Eq.trans (show back q (bend (q-z))*((D:ℂ)+c*z) = z from hh)
        (show w*((D:ℂ)+c*z) = z from h).symm)
  exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,hh'⟩

theorem back_ball (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/1000) :
    back q '' (bend '' ((fun z => q-z) '' ball (pole ρ) ρ)) =
      ball (pole (backRadius q ρ)) (backRadius q ρ) :=
  back_ball_of_small hq hr (hs.trans (by norm_num))

end UniqueCFT.Geometry.RepairArc
end
