module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitResidual
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Negative residuals can only come from transport already paid for,
positive ones from transport still to come. In particular a first
moment at a cut is controlled without summing the absolute charges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℕ} {J : ι → E} {p : ℕ → E} {w α : ι → ℝ} {k n : ℕ}

theorem residual_step (p : ℕ → E) (z : ι → ℕ) (J : ι → E) (w α : ι → ℝ) (k : ℕ) :
    residual p z J w α (k+1)-residual p z J w α k =
      received z w α (k+1) - ⟪flow z J w k,p (k+1)-p k⟫ := by
  rw [residual,residual,received,flow,sum_inner,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (z i) (k+1) with h|h|h
  · have hi := Nat.le_of_lt_succ h
    rw [ite_eq_left h.le,ite_eq_left hi,ite_eq_right h.ne,ite_eq_left hi,real_inner_smul_left]
    simp only [inner_sub_right]
    ring
  · simp [h]
  simp [h.not_ge,(lt_trans (Nat.lt_succ_self k) h).not_ge,h.ne']

theorem residual_range (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i) {a b : ℕ} (hab : a ≤ b) :
    residual p z J w α a - residual p z J w α b ≤
      ∑ i ∈ Ico a b, ‖p (i+1)-p i‖ * ‖flow z J w i‖ := by
  have hs (i : ℕ) : -(residual p z J w α (i+1)-residual p z J w α i) ≤
      ‖p (i+1)-p i‖ * ‖flow z J w i‖ := by
    rw [residual_step,neg_sub,mul_comm]
    exact (sub_le_self _ (received_nonneg hw ha)).trans (real_inner_le_norm _ _)
  have hh := sum_le_sum (s := Ico a b) fun i _ => hs i
  rw [sum_neg_distrib,sum_Ico_eq_sub _ hab,sum_range_sub (residual p z J w α),
    sum_range_sub (residual p z J w α),sub_sub_sub_cancel_right,neg_sub] at hh
  exact hh

theorem residual_bounds (hz : ∀ i, z i ≤ n)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i) (hJ : net J w = 0)
    (hm : (∑ i, w i * ⟪J i,p (z i)⟫) = -(∑ i, w i * α i)) (hk : k ≤ n) :
    -(∑ i ∈ range k, ‖p (i+1)-p i‖ * ‖flow z J w i‖) ≤ residual p z J w α k ∧
    residual p z J w α k ≤ ∑ i ∈ Ico k n, ‖p (i+1)-p i‖ * ‖flow z J w i‖ := by
  have h₀ : 0 ≤ residual p z J w α 0 := by
    rw [residual_first (fun i _ => Nat.zero_le i)]
    exact received_nonneg hw ha
  have h₁ : residual p z J w α n = 0 := by
    refine residual_last ?_ hJ hm
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hz j
  have hh := residual_range (z := z) (J := J) (p := p) hw ha (Nat.zero_le k)
  have ht := residual_range (z := z) (J := J) (p := p) hw ha hk
  rw [h₁,sub_zero] at ht
  rw [Nat.Ico_zero_eq_range] at hh
  exact ⟨by linarith only [hh,h₀],ht⟩

theorem abs_residual_le (hz : ∀ i, z i ≤ n)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i) (hJ : net J w = 0)
    (hm : (∑ i, w i * ⟪J i,p (z i)⟫) = -(∑ i, w i * α i)) (k : ℕ) :
    |residual p z J w α k| ≤ cost (fun i => ‖p (i+1)-p i‖) n z J w := by
  have h (i : ℕ) := mul_nonneg (norm_nonneg (p (i+1)-p i)) (norm_nonneg (flow z J w i))
  rcases le_or_gt k n with hk|hk
  · obtain ⟨hl,hr⟩ := residual_bounds hz hw ha hJ hm hk
    refine abs_le.mpr ⟨le_trans (neg_le_neg ?_) hl,hr.trans ?_⟩
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => h i
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      fun i _ _ => h i
  rw [residual_last _ hJ hm,abs_zero]
  · exact sum_nonneg fun i _ => h i
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (hz j).trans hk.le

end UniqueCFT.Rigidity.Velocity.Circuit
end
