module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Either a remaining charge can be left at the endpoint, or a
controlled fraction of the already grouped charges absorbs it.
The norm of the full vertical sum bounds the amount left over. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


def steep (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ) (K : ℝ) (x : E) :=
  K * ‖P x‖ ≤ |L x|

theorem steep.weaken {x : E} {K' : ℝ} (h : steep P L K x) (hk : K' ≤ K) :
    steep P L K' x := (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans h

theorem steep.smul {x : E} (h : steep P L K x) (t : ℝ) :
    steep P L K (t • x) := by
  rw [steep,map_smul,map_smul,norm_smul,Real.norm_eq_abs,smul_eq_mul,
    abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem reserve (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (hK : 1 ≤ K)
    (x : E) (g : J → E) (hg : ∀ j, steep P L (16*K) (g j)) :
    (‖P x‖ ≤ 2*‖P (x+∑ j, g j)‖ ∧ ‖x‖ ≤ (2*K+2)*‖P (x+∑ j, g j)‖) ∨
      ∃ t : J → ℝ, (∀ j, t j ∈ Set.Icc (0:ℝ) 1) ∧
        steep P L K (x + ∑ j, t j • g j) ∧
        ∑ j, t j * ‖g j‖ ≤ 8*K*‖P x‖ := by
  have hk := zero_lt_one.trans_le hK
  by_cases hx : steep P L K x
  · right
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl,zero_le_one⟩,by simpa using hx,?_⟩
    simpa only [zero_mul,sum_const_zero] using
      (show (0:ℝ) ≤ 8*K*‖P x‖ by positivity)
  have hl := lt_of_not_ge hx
  by_cases he : ‖P x‖ ≤ 2*‖P (x+∑ j, g j)‖
  · left
    exact ⟨he,by linarith only [he,h x,hl,mul_le_mul_of_nonneg_left he hk.le]⟩
  right
  have hr := lt_of_not_ge he
  have hp : 0 < ‖P x‖ := lt_of_le_of_lt (by positivity) hr
  have hv := norm_sub_le (P (x+∑ j, g j)) (∑ j, P (g j))
  rw [map_add,map_sum,add_sub_cancel_right] at hv
  rw [map_add,map_sum] at hr
  have hb : ‖P x‖ ≤ 2*∑ j, ‖P (g j)‖ :=
    by linarith only [hv,hr,norm_sum_le (univ : Finset J) (fun j => P (g j))]
  have he' : 2*(4*K*‖P x‖) ≤ ∑ j, |L (g j)| := by
    have hh : ∑ j, 16*K*‖P (g j)‖ ≤ ∑ j, |L (g j)| :=
      sum_le_sum fun j _ => hg j
    rw [← mul_sum] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hb hk.le]
  obtain ⟨t,ht,hs,heq⟩ := select_charge (fun j => L (g j)) (by positivity) he'
  refine ⟨t,ht,?_,?_⟩
  · have hv' : K * ‖∑ j, t j • P (g j)‖ ≤ K*‖P x‖ := by
      have hu : ∑ j, 16*K*‖t j • P (g j)‖ ≤ ∑ j, t j*|L (g j)| := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul_of_nonneg (ht j).1,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hg j) (ht j).1
      rw [hs,← mul_sum] at hu
      have hn := mul_le_mul_of_nonneg_left
        (norm_sum_le univ (fun j => t j • P (g j))) hk.le
      linarith only [hu,hn,mul_nonneg hk.le hp.le]
    rw [steep,map_add,map_add,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    have ht' := abs_sub (L x + ∑ j, t j * L (g j)) (L x)
    rw [add_sub_cancel_left,heq] at ht'
    have h₁ := mul_le_mul_of_nonneg_left
      (norm_add_le (P x) (∑ j, t j • P (g j))) hk.le
    linarith only [hl,h₁,ht',hv',mul_nonneg hk.le hp.le]
  calc
    _ ≤ ∑ j, 2*(t j * |L (g j)|) := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm 2]
      have hu : ‖P (g j)‖ ≤ |L (g j)| :=
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hK] : (1:ℝ) ≤ 16*K)).trans (hg j)
      exact mul_le_mul_of_nonneg_left (by linarith only [hu,h (g j)]) (ht j).1
    _ = 8*K*‖P x‖ := by rw [← mul_sum,hs]; ring

end UniqueCFT.Rigidity.Velocity.Circuit
end
