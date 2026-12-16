module

public import UniqueCFT.Lattice.Report.Speed.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the radii 8r and 8(r+1). No relation between the
numbers of outcomes in the two finite calculations is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open scoped Classical

theorem compare_sum {I : Type*} {J K S : Finset I} {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hJ : J ⊆ K) (hS : S ⊆ J) (f g : I → ℝ)
    (hi : ∀ i ∈ S, dist (g i) (f i) ≤ 2*e) (hf : ∀ i ∉ S, |f i| ≤ d)
    (hg : ∀ i ∉ S, |g i| ≤ e) :
    dist (∑ i ∈ K, g i) (∑ i ∈ J, f i) ≤ K.card * (2*(d+e)) := by
  have h (i : I) : |g i - (if i ∈ J then f i else 0)| ≤ 2*(d+e) := by
    by_cases hs : i ∈ S
    · rw [ite_eq_left (hS hs), ← Real.dist_eq]
      exact (hi i hs).trans (by linarith only [hd])
    split
    · exact ((abs_sub _ _).trans (add_le_add (hg i hs) (hf i hs))).trans
        (by linarith only [hd,he])
    · rw [sub_zero]
      linarith only [hg i hs,hd,he]
  have hsum : (∑ i ∈ J, f i) = ∑ i ∈ K, if i ∈ J then f i else 0 := by
    rw [← Finset.sum_filter,show K.filter (fun i => i ∈ J) = J from by
      ext i
      exact Finset.mem_filter.trans ⟨And.right,fun hi => ⟨hJ hi,hi⟩⟩]
  rw [Real.dist_eq,hsum,← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s r j : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}
    {h : Space P.menu.A} {B : ℝ}

def bill (P : Protocol ν p) (w : Weight) (n r j : ℕ) :=
  (((input n j).card:ℝ) + (box j).card) * (2 * (expense P w r (8*r) + expense P w r j))

theorem bill_nonneg (P : Protocol ν p) (w : Weight) (n r j : ℕ) :
    0 ≤ bill P w n r j :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num)
    (add_nonneg (expense_nonneg _ _ _ _) (expense_nonneg _ _ _ _)))

namespace Realized

variable (hy : D.Realized W Y) (hn : 32 ≤ n) (hr : 1 ≤ r) (hj : 8*r ≤ j)
    (hp : 0 < B) (hb : 4*(w.cost * ‖h‖) ≤ B)
    (hc : ∀ x k z, |D.response x (W.radial w a) h k z| ≤ B)

include hy hn hr hj hp hb in
theorem micro_estimate (x : Site → P.menu.A) :
    dist (∑ i ∈ input n j, D.microGap j x (W.radial w a) h i)
      (∑ i ∈ input n (8*r), D.microGap (8*r) x (W.radial w a) h i) ≤
    (input n j).card * (2*(B * expense P w r (8*r) + B * expense P w r j)) := by
  refine compare_sum (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (box_sub (Nat.mul_le_mul_left n (Nat.add_le_add_right hj 2)))
    (Zone.near_subset hn hr le_rfl) _ _ ?_
    (fun _ hi => hy.micro_outside le_rfl hp hb x hi)
    (fun _ hi => hy.micro_outside hj hp hb x hi)
  intro i hi
  rw [microGap,microGap,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    (hy.micro_inside hn hr hj hp hb x hi) (hy.micro_inside hn hr hj hp hb (changed a x) hi))

include hy hr hj hp hc in
theorem coarse_estimate (x : Site → P.menu.A) :
    dist (∑ i ∈ box j, D.coarseGap j x (W.radial w a) h i)
      (∑ i ∈ box (8*r), D.coarseGap (8*r) x (W.radial w a) h i) ≤
    (box j).card * (2*(B * expense P w r (8*r) + B * expense P w r j)) := by
  refine compare_sum (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (box_sub hj) (Zone.inner_subset hr le_rfl) _ _ ?_
    (fun _ hi => hy.coarse_outside le_rfl hp hc x hi)
    (fun _ hi => hy.coarse_outside hj hp hc x hi)
  intro i hi
  rw [coarseGap,coarseGap,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    (hy.coarse_inside hr hj hp hc x hi) (hy.coarse_inside hr hj hp hc (changed a x) hi))

include hy hn hr hj hp in
set_option synthInstance.maxHeartbeats 100000 in
theorem slope_dist (hb : 4*w.cost ≤ B)
    (hc : ∀ z b, FirstOrder (D.logLetter z b) (P.region w) B)
    (x : Site → P.menu.A) :
    ‖fderiv ℝ (D.trial j x) (W.radial w a) - fderiv ℝ (D.trial (8*r) x) (W.radial w a)‖ ≤
      B * bill P w n r j := by
  apply ContinuousLinearMap.opNorm_le_bound' _ (mul_nonneg hp.le (bill_nonneg _ _ _ _ _))
  intro v hv
  have hv' := mul_pos hp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
  have h₁ := hy.micro_estimate hn hr hj hv'
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      : 4 * (w.cost * ‖v‖) ≤ B * ‖v‖) x
  have h₂ := hy.coarse_estimate hr hj hv'
    (h := v) (fun y k z => D.response_bound y _ v hc (W.radial_mem w a) k z) x
  rw [sub_apply,Real.norm_eq_abs,← Real.dist_eq,derivative,derivative]
  exact ((dist_add_add_le _ _ _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold bill; ring)

end Realized
end UniqueCFT.Report.Radial.Step
end
