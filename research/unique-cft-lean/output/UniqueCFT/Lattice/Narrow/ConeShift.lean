module

public import UniqueCFT.Lattice.Narrow.Inward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability of inward motion under a perturbation of the distance
threshold. The derivative need only be small on one chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.InwardCone

open Set Metric

variable {U : Set ℂ} {q e z w : ℂ} {r κ a : ℝ}

theorem of_dense (hr : 0 < r) (hk : 0 < κ) (he : ‖e‖ = 1)
    (hi : ∀ p ∈ U ∩ ball q (4*r), ∀ a ∈ Ioo (0:ℝ) (2*r),
      ball (p + a • e) (κ*a) ⊆ closure U) : InwardCone U q r κ e := by
  refine ⟨hr,hk,he,?_⟩
  rintro p ⟨hp,hq⟩ a ha w hw
  let S := ball q (4*r) ∩ (fun z => z + a • e) ⁻¹' (ball w (κ*a))
  have ho : IsOpen S := isOpen_ball.inter (isOpen_ball.preimage (continuous_id.add continuous_const))
  have hm : p ∈ S := ⟨hq,mem_ball'.mpr (mem_ball.mp hw)⟩
  obtain ⟨z,hz,hu⟩ := (_root_.mem_closure_iff.mp hp) S ho hm
  exact hi z ⟨hu,hz.1⟩ _ ha (mem_ball'.mpr (mem_ball.mp hz.2))

theorem step_dist (he : ‖e‖ = 1) (ha : 0 < a)
    (hw : w ∈ ball (z + a • e) (min κ 1 / 4 * a)) : dist w z ≤ 2*a := by
  have hh : dist (z+a • e) z = a := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos ha]
  rw [mem_ball] at hw
  linarith only [dist_triangle w (z+a • e) z,hw,hh,ha,
    mul_le_mul_of_nonneg_right (min_le_right κ 1) ha.le]

theorem step_region (he : ‖e‖ = 1) (hz : z ∈ ball q (4*(r/8))) (ha : a ∈ Ioo 0 (2*(r/8)))
    (hw : w ∈ ball (z + a • e) (min κ 1 / 4 * a)) : w ∈ ball q r := by
  rw [mem_ball] at hz ⊢
  linarith only [dist_triangle w z q,step_dist he ha.1 hw,ha.2,hz]

theorem step_reverse (hw : w ∈ ball (z + a • -e) (min κ 1 / 4 * a)) :
    z ∈ ball (w + a • e) (min κ 1 / 4 * a) := by
  rw [mem_ball,smul_neg,←sub_eq_add_neg,dist_eq_norm,sub_sub_eq_add_sub] at hw
  rw [mem_ball,dist_comm,dist_eq_norm]
  exact hw

theorem decrease (h : InwardCone U q r κ e) (hn : U.Nonempty)
    (hz : z ∈ ball q r) (hd : infDist z U ≤ r) (ha : a ∈ Ioo 0 (2*r))
    (hw : w ∈ ball (z + a • e) (min κ 1 / 4 * a)) (hp : 0 < infDist w U) :
    infDist w U + κ/4 * dist w z < infDist z U := by
  obtain ⟨p,hu,hzp⟩ := exists_mem_closure_infDist_eq_dist hn z
  have hc : p ∈ ball q (4*r) := by
    rw [mem_ball] at hz ⊢
    linarith only [dist_triangle_left p q z,hd,hzp,hz,h.radius]
  have hi := h.slide p ⟨hu,hc⟩ a ha
  have hh : Disjoint (ball w (infDist w U)) (ball (p+a • e) (κ*a)) := by
    rw [← infDist_closure]
    exact disjoint_ball_infDist.mono_right hi
  have hy := (disjoint_ball_ball_iff hp (mul_pos h.width ha.1)).mp hh
  have ht := dist_triangle w (z+a • e) (p+a • e)
  rw [dist_add_right] at ht
  have hx := step_dist h.unit ha.1 hw
  rw [mem_ball] at hw
  linarith only [hy,ht,hzp,hw,mul_le_mul_of_nonneg_left hx h.width.le,
    mul_le_mul_of_nonneg_right (min_le_left κ 1) ha.1.le,mul_pos h.width ha.1]

end UniqueCFT.Narrow.InwardCone
end
