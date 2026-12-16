module

public import UniqueCFT.Analysis.Rigidity.Velocity.Halfspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact projection across a half-space. The omitted edges have
nonnegative flux. A cut at positive height also gives a bound in the
weighted norm that occurs in the dual infeasibility certificate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def upper (p : ℕ → E) (n : ℕ) (e : E) (t : ℝ) :=
  (range (n+1)).filter (fun i => t < ⟪e,p i⟫)

def crossing (t x y : ℝ) := (y-x)*((if t < y then 1 else 0) - (if t < x then 1 else 0))

theorem crossing_eq (t x y : ℝ) :
    crossing t x y = if (x ≤ t ∧ t < y) ∨ (y ≤ t ∧ t < x) then |y-x| else 0 := by
  rcases lt_or_ge t x with hx|hx <;> rcases lt_or_ge t y with hy|hy
  · simp [crossing,hx,hy,hx.not_ge,hy.not_ge]
  · simp [crossing,hx,hy,hy.not_gt,abs_of_nonpos (sub_nonpos.mpr (hy.trans hx.le)),hx.not_ge]
  · simp [crossing,hx,hy,hx.not_gt,abs_of_nonneg (sub_nonneg.mpr (hx.trans hy.le)),hy.not_ge]
  simp [crossing,hx,hy,hx.not_gt,hy.not_gt]

theorem crossing_nonneg (t x y : ℝ) : 0 ≤ crossing t x y := by
  rw [crossing_eq]
  split
  · exact abs_nonneg _
  exact le_rfl

variable [FiniteDimensional ℝ E] (F : E → ℝ) (p : ℕ → E) (b a : ℕ → ℝ)
    {l : ℕ → ℝ} {n : ℕ} (hl : l n = 0)

include hl

theorem upper_exact (e : E) (t : ℝ) :
    (∑ i ∈ range n, l i * crossing t ⟪e,p i⟫ ⟪e,p (i+1)⟫) +
    (∑ i ∈ upper p n e t, (b i * ⟪e,gradient F (p i)⟫ + a i * ⟪e,p i⟫)) =
    ∑ i ∈ upper p n e t, ⟪e,force F p l b a i⟫ := by
  let V := fun i => (if t < ⟪e,p i⟫ then (1:ℝ) else 0) • e
  have hm (i : ℕ) (x : E) : ⟪x,V i⟫ = if t < ⟪e,p i⟫ then ⟪e,x⟫ else 0 := by
    unfold V
    split
    · rw [one_smul,real_inner_comm]
    rw [zero_smul,inner_zero_right]
  have he (i : ℕ) : ⟪p (i+1)-p i,V (i+1)-V i⟫ = crossing t ⟪e,p i⟫ ⟪e,p (i+1)⟫ := by
    unfold V crossing
    rw [← sub_smul,real_inner_smul_right,real_inner_comm e,inner_sub_right,mul_comm]
  simpa only [he,hm,inner_add_right,real_inner_smul_right,upper,sum_filter] using
    test_eq F p b a hl V

theorem threshold (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ upper p n e t, b i * ⟪e,gradient F (p i)⟫) ≤
      ∑ i ∈ upper p n e t, ‖force F p l b a i‖ := by
  refine le_trans ?_ (sum_le_sum fun i _ =>
    (real_inner_le_norm e (force F p l b a i)).trans_eq (by rw [he,one_mul]))
  rw [← upper_exact F p b a hl, sum_add_distrib]
  exact (le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (ha i) (ht.trans (mem_filter.mp hi).2.le))).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (hℓ i) (crossing_nonneg ..)))

theorem threshold_weighted (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    {e : E} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    t*(∑ i ∈ upper p n e t, b i * ⟪e,gradient F (p i)⟫) ≤
      ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  refine (mul_le_mul_of_nonneg_left (threshold F p b a hl hℓ ha he ht) ht).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show upper p n e t ⊆ range (n+1) from filter_subset _ _)
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mem_filter.mp hi).2.le.trans ((real_inner_le_norm e (p i)).trans_eq (by rw [he,one_mul]))

end UniqueCFT.Rigidity.Velocity
end
