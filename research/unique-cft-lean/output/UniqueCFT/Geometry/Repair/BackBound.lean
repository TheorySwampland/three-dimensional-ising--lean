module

public import UniqueCFT.Geometry.Repair.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the reversed anchor throughout the small contact
chart. They apply also when the contact is on either coordinate axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set
open scoped ComplexConjugate

variable {q z : ℂ} {ρ : ℝ}

theorem back_divisor (hq : ‖q‖ ≤ 1/10) : ‖divisor q‖ ∈ Icc (29/30 : ℝ) (31/30) := by
  have he : ‖Complex.I*q/3‖ = ‖q‖/3 := by
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
  rw [divisor]
  constructor
  · refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [norm_one,he]
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,he]
  linarith

theorem backScale_bounds (hq : ‖q‖ ≤ 1/10) : backScale q ∈ Icc (9/10 : ℝ) (11/10) := by
  obtain ⟨hl,hu⟩ := back_divisor hq
  exact ⟨(show (9:ℝ)/10 ≤ (29/30)^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hl _),
    (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by norm_num)⟩

theorem backScale_pos (hq : ‖q‖ ≤ 1/10) : 0 < backScale q :=
  lt_of_lt_of_le (by norm_num) (backScale_bounds hq).1

theorem backCoeff_bound (hq : ‖q‖ ≤ 1/10) : ‖backCoeff q‖ ≤ 1/2 := by
  rw [backCoeff_eq,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_conj,
    show ‖(3:ℂ)‖ = 3 by norm_num]
  linarith only [(back_divisor hq).2]

theorem back_denom (hq : ‖q‖ ≤ 1/10) (hr : 0 ≤ ρ) (hs : ρ ≤ 1/10) :
    backScale q + 2*ρ*(backCoeff q).im ∈ Icc (4/5 : ℝ) (6/5) := by
  have hc := abs_le.mp ((Complex.abs_im_le_norm _).trans (backCoeff_bound hq))
  obtain ⟨hl,hu⟩ := backScale_bounds hq
  constructor
  · linarith only [hl,hs,mul_le_mul_of_nonneg_left hc.1 hr]
  linarith only [hu,hs,mul_le_mul_of_nonneg_left hc.2 hr]

theorem backRadius_bounds (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10) :
    backRadius q ρ ∈ Icc (ρ/2) (2*ρ) := by
  obtain ⟨hl,hu⟩ := back_denom hq hr.le hs
  have hd : 0 < backScale q + 2*ρ*(backCoeff q).im := lt_of_lt_of_le (by norm_num) hl
  rw [backRadius,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · linarith only [hr,mul_le_mul_of_nonneg_left hu hr.le]
  linarith only [hr,mul_le_mul_of_nonneg_left hl hr.le]

theorem backRadius_pos (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10) :
    0 < backRadius q ρ := (half_pos hr).trans_le (backRadius_bounds hq hr hs).1

theorem back_inside (hq : ‖q‖ ≤ 1/10) (hr : 0 < ρ) (hs : ρ ≤ 1/10)
    (hz : (q-z).im < 3) :
    edge (backRadius q ρ) (back q (bend (q-z))) < 0 ↔ edge ρ z < 0 :=
  (back_relates ((Complex.im_le_norm _).trans_lt (hq.trans_lt (by norm_num))) hz).inside
    (backScale_pos hq) (lt_of_lt_of_le (by norm_num) (back_denom hq hr.le hs).1)

theorem backScale_one (hq : q.im ≤ 0) : 1 ≤ backScale q := by
  have h : 1 ≤ (divisor q).re := by
    simp [divisor]
    linarith
  exact le_trans (by norm_num : (1:ℝ) ≤ 1^2)
    (pow_le_pow_left₀ zero_le_one (h.trans (Complex.re_le_norm _)) _)

theorem backCoeff_im (hq : q.im ≤ 0) : (backCoeff q).im ≤ -1/3 := by
  change -(1-q.im/3)/3 ≤ -1/3
  linarith only [hq]

theorem backCoeff_re (hq : 0 ≤ q.re) : (backCoeff q).re ≤ 0 := by
  change -q.re/9 ≤ 0
  linarith only [hq]

theorem exists_backRadius (hq : ‖q‖ ≤ 1/10) :
    ∃ ρ ∈ Icc (1/4000 : ℝ) (1/1000), backRadius q ρ = 1/2000 := by
  obtain ⟨hl,hu⟩ := backScale_bounds hq
  obtain ⟨ha,hb⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans (backCoeff_bound hq))
  let t := 2000 - 2*(backCoeff q).im
  have ht : 0 < t := by unfold t; linarith only [hb]
  let u := backScale q/t
  have hv : u ∈ Icc (1/4000 : ℝ) (1/1000) := by
    unfold u
    rw [mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht]
    unfold t
    constructor <;> linarith only [ha,hb,hl,hu]
  have hp : 0 < u := by linarith only [hv.1]
  have hd := (back_denom hq hp.le (show u ≤ 1/10 by linarith only [hv.2])).1
  refine ⟨u,hv,?_⟩
  rw [backRadius,div_eq_iff (by linarith only [hd] :
    backScale q + 2*u*(backCoeff q).im ≠ 0)]
  have he : u * (2000-2*(backCoeff q).im) = backScale q := div_mul_cancel₀ _ ht.ne'
  linarith only [he]

end UniqueCFT.Geometry.RepairArc
end
