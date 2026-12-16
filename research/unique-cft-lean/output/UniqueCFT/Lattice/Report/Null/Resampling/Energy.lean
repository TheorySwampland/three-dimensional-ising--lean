module

public import UniqueCFT.Lattice.Report.Null.Resampling.Control
public import UniqueCFT.Lattice.Report.Projection.Pull
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Varying the true exterior changes each ordered summand by an
exponential tail. The full score costs only a factor of the number
of sites in the box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open Instrument (overwrite)
open Allowed (evaluation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle)
open scoped Classical

variable {Y : Type} [Fintype Y] (w : Weight) (a : Y) (u : Space Y)
    {k h : ℕ} {x y : Site → Y}

omit [Fintype Y] in
private theorem eval_agree (hk : k ≤ h) (he : ∀ i ∈ box h, x i = y i)
    (z : Word Y k) (i : ↥(box k)) (b : Y) (j : Site) (hj : j ∈ around 0 (h-k)) :
    evaluation i.val (overwrite (box k) x z) b j =
      evaluation i.val (overwrite (box k) y z) b j := by
  have ht := mem_around.mp hj
  rw [sub_zero] at ht
  have hi := mem_box_iff_latticeRadius_le.mp i.property
  have hn := radius_triangle (j+i.val) i.val 0
  rw [sub_zero,sub_zero,add_sub_cancel_right] at hn
  have hh := he (j+i.val) (mem_box_iff_latticeRadius_le.mpr (by omega))
  by_cases hz : j = 0
  · simp [evaluation,hz]
  simp only [evaluation,Function.update_of_ne hz,overwrite,hh]

private theorem eval_dist (hk : k ≤ h) (he : ∀ i ∈ box h, x i = y i)
    (z : Word Y k) (i : ↥(box k)) (b : Y) :
    dist (read w (evaluation i.val (overwrite (box k) x z) b) u)
      (read w (evaluation i.val (overwrite (box k) y z) b) u) ≤
        2*w.cost*‖u‖ * w.value⁻¹^(h-k) := by
  have ht := Projection.read_diff w u (eval_agree hk he z i b)
  rw [← le_inv_mul_iff₀ (pow_pos w.pos _),←inv_pow,mul_comm] at ht
  rw [Real.dist_eq]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nonneg.mpr w.pos.le) w.decay.le (Nat.le_succ _))
    (mul_nonneg (mul_nonneg zero_le_two w.cost_pos.le) (norm_nonneg _)))

theorem score_variation (hk : k ≤ h) (he : ∀ i ∈ box h, x i = y i) (z : Word Y k) :
    |score w x z (fun _ => a) u - score w y z (fun _ => a) u| ≤
      (box k).card * (4*w.cost*‖u‖ * w.value⁻¹^(h-k)) := by
  rw [score,score,ordered,ordered,sum_apply,sum_apply,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : ↥(box k), 4*w.cost*‖u‖ * w.value⁻¹^(h-k))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.dist_eq,increment,increment,sub_apply,sub_apply]
    refine (dist_sub_sub_le _ _ _ _).trans ((add_le_add
      (eval_dist w u hk he _ _ _) (eval_dist w u hk he _ _ _)).trans_eq ?_)
    ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

private theorem card_price (k : ℕ) : ((box k).card:ℝ) ≤ 8 * (1+(k:ℝ))^3 := by
  rw [show ((box k).card:ℝ) = (2*(k:ℝ)+1)^3 from box_card_cast k]
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(k:ℝ)+1 ≤ 2*(1+(k:ℝ)) by linarith) 3).trans_eq ?_
  ring

set_option synthInstance.maxHeartbeats 100000 in
theorem score_controlled :
    Controlled w (fun k (x : Site → Y) z => score w x (S := box k) z (fun _ => a) u) := by
  have hp := w.cost_pos
  refine ⟨3,32*w.cost*‖u‖,by positivity,fun k => ⟨fun x z => ?_,?_⟩⟩
  · have ht := score_dist w x z (fun _ => a) u 0
    rw [map_zero,dist_zero_right,Real.norm_eq_abs,dist_zero_right] at ht
    refine ht.trans ((mul_le_mul (card_price k)
      (show 2*w.cost*‖u‖ ≤ 4*w.cost*‖u‖ by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hp.le) (norm_nonneg _))
      (by positivity) (by positivity)).trans_eq ?_)
    ring
  intro h hk x y he z
  have hv := w.pos
  exact (score_variation w a u hk he z).trans
    ((mul_le_mul_of_nonneg_right (card_price k) (by positivity)).trans_eq (by ring))

end UniqueCFT.Report.Null.Resampling
end
