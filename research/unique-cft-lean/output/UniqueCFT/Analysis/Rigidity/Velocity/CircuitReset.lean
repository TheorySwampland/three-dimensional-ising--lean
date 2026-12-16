module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitStrength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test the moments of all strong-tension blocks simultaneously.
The displacement resets on a light edge. At each reset one also
retains the slack between its tension and the threshold, multiplied
by the displacement accumulated since the preceding reset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} {n : ℕ} {J p : ℕ → E}

def reset (J p : ℕ → E) (t : ℝ) : ℕ → E
  | 0 => 0
  | i+1 => if t < ‖incoming J (i+1)‖ then reset J p t i + (p (i+1)-p i) else 0

def reserveCost (J p : ℕ → E) (t : ℝ) (i : ℕ) :=
  max (‖incoming J (i+1)‖-t) 0 * ‖p (i+1)-p i‖ +
  max (t-‖incoming J (i+1)‖) 0 * ‖reset J p t i‖

def storage (J p : ℕ → E) (t : ℝ) (i : ℕ) :=
  ⟪incoming J i,reset J p t i⟫ - t*‖reset J p t i‖

theorem reset_step (ht : 0 ≤ t) (i : ℕ)
    (hi : ⟪incoming J (i+1),p (i+1)-p i⟫ = ‖incoming J (i+1)‖ * ‖p (i+1)-p i‖) :
    ⟪J i,reset J p t i⟫ + reserveCost J p t i ≤ storage J p t (i+1) - storage J p t i := by
  have he : ⟪incoming J (i+1),reset J p t i⟫ =
      ⟪incoming J i,reset J p t i⟫ + ⟪J i,reset J p t i⟫ := by
    rw [incoming_next,inner_add_left]
  unfold reserveCost storage
  rcases lt_or_ge t ‖incoming J (i+1)‖ with h|h
  · rw [max_eq_left (sub_nonneg.mpr h.le),max_eq_right (sub_nonpos.mpr h.le),
      zero_mul,add_zero,reset,ite_eq_left h,inner_add_right,hi,he]
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le (reset J p t i) (p (i+1)-p i)) ht]
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
    zero_mul,zero_add,reset,ite_eq_right h.not_gt,inner_zero_right,
    norm_zero,mul_zero]
  linarith only [he,real_inner_le_norm (incoming J (i+1)) (reset J p t i)]

theorem reset_moment (ht : 0 ≤ t) (hz : incoming J (n+1) = 0)
    (h : ∀ i, ⟪incoming J (i+1),p (i+1)-p i⟫ = ‖incoming J (i+1)‖ * ‖p (i+1)-p i‖) :
    (∑ i ∈ range (n+1), ⟪J i,reset J p t i⟫) +
      (∑ i ∈ range (n+1), reserveCost J p t i) ≤ 0 := by
  have hs := sum_le_sum (s := range (n+1)) fun i _ => reset_step ht i (h i)
  rw [sum_add_distrib,sum_range_sub (storage J p t)] at hs
  refine hs.trans ?_
  rw [storage,storage,hz,inner_zero_left,reset,inner_zero_right,norm_zero,
    mul_zero,sub_zero,sub_zero]
  exact sub_nonpos.mpr (mul_nonneg ht (norm_nonneg _))

variable [FiniteDimensional ℝ E] {F : E → ℝ} {l u w : ℕ → ℝ}

theorem current_reset (F : E → ℝ) (p : ℕ → E) (u w : ℕ → ℝ)
    (hℓ : ∀ i, 0 ≤ l i) (hl : l n = 0) (ht : 0 ≤ t) :
    let J := Velocity.current F p l u w
    (∑ i ∈ range (n+1), ⟪J i,reset J p t i⟫) +
      (∑ i ∈ range (n+1), reserveCost J p t i) ≤ 0 := by
  refine reset_moment ht (current_zero F p u w hl) (fun i => ?_)
  rw [incoming,current_sum,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_smul_of_nonneg (hℓ i),sq,mul_assoc]

end UniqueCFT.Rigidity.Velocity.Circuit
end
