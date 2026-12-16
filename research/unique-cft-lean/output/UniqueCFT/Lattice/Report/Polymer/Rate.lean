module

public import UniqueCFT.Lattice.Report.Polymer.Trace
public import UniqueCFT.Lattice.Report.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single cutoff for the expansion of one hidden cell. The
exploration rate is in the one-norm, and only one unresolved
marginal at the present volume occurs in each sampling recursion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

def radius : ℝ := 1 + 1/262144

def budget : ℝ := 1 + 1/1024

def gap : ℝ := 1/65536

theorem radius_gt : 1 < radius := by norm_num [radius]

theorem budget_gt : 1 < budget := by norm_num [budget]

theorem gap_pos : 0 < gap := by norm_num [gap]

theorem gap_lt : gap < 1 := by norm_num [gap]

theorem radius_bound : radius^8 ≤ 1 + 1/16384 := by norm_num [radius]

theorem budget_bound : budget^343 ≤ 2 := by
  have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -(1/1024)) 343
  have hu : (1/2:ℝ) ≤ (1 + -(1/1024:ℝ))^343 := by
    refine le_trans ?_ hh
    norm_num
  have he : budget * (1 + -(1/1024)) ≤ 1 := by norm_num [budget]
  have h₁ := pow_le_pow_left₀ (by norm_num [budget]) he 343
  rw [mul_pow,one_pow] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left hu
    (pow_nonneg (zero_le_one.trans budget_gt.le) _)).trans h₁
  linarith only [h₂]

theorem around_card (i : Site) : (around i 3).card ≤ 343 := by
  have he : ((box 3).card : ℝ) = 343 := (box_card_cast 3).trans (by norm_num)
  exact Finset.card_image_le.trans (show (box 3).card = 343 by exact_mod_cast he).le

def leading (D : ℝ) := radius^8 * 1 + D * (budget^343 * (radius^8 * Reach.rate))

private theorem leading_estimate (hd : 1 ≤ D) :
    leading D ≤ 1 + 1/16384 + D * (2 * ((1+1/16384) * Reach.rate)) := by
  rw [leading,mul_one]
  exact add_le_add radius_bound (mul_le_mul_of_nonneg_left
    (mul_le_mul budget_bound (mul_le_mul_of_nonneg_right radius_bound Reach.rate_pos.le)
      (mul_nonneg (by positivity) Reach.rate_pos.le) (by norm_num)) (zero_le_one.trans hd))

theorem leading_step (hd : budget ≤ D) :
    leading D ≤ budget + (D-budget)/2 := by
  have h := leading_estimate (budget_gt.le.trans hd)
  unfold budget at hd ⊢
  unfold Reach.rate at h
  linarith only [h,hd]

theorem leading_margin : (leading budget + gap) + gap * budget ≤ budget := by
  have h := leading_estimate budget_gt.le
  have he : leading budget ≤ 1 + 1/16384 + (1+1/1024) * (2*((1+1/16384)*(1/4096))) := h
  exact (add_le_add (add_le_add he le_rfl) le_rfl).trans (by norm_num [budget,gap])

end UniqueCFT.Report.Polymer
end
