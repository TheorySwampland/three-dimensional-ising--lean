module

public import UniqueCFT.Analysis.Rigidity.Velocity.Halfspace
import Mathlib.Tactic.Linarith

/-! Multiplication by a scalar function of projected height. The
offset of the positive part may be any nonnegative height, and the
ramp may also be capped at an arbitrary nonnegative level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → ℝ) (p : ℕ → E) (b a : ℕ → ℝ) {l : ℕ → ℝ} {n : ℕ}
    (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 ≤ a i)
    {e : E} (he : ‖e‖ = 1)

include hl hℓ ha he

theorem gradient_test {φ : ℝ → ℝ} (hφ : Monotone φ) (hh : ∀ s, 0 ≤ s*φ s) :
    (∑ i ∈ range (n+1), b i * ⟪e,gradient F (p i)⟫ * φ ⟪e,p i⟫) ≤
      ∑ i ∈ range (n+1), ‖force F p l b a i‖ * |φ ⟪e,p i⟫| := by
  have ht := test_le F p b a hl hℓ he hφ 0
  simp only [sub_zero,inner_add_right,real_inner_smul_right] at ht
  refine le_trans (sum_le_sum fun i _ => ?_) ht
  rw [add_mul,mul_assoc (a i)]
  exact le_add_of_nonneg_right (mul_nonneg (ha i) (hh _))

theorem gradient_bounded {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hφ₀ : φ 0 = 0) (hφ₁ : ∀ s, |φ s| ≤ |s|) :
    (∑ i ∈ range (n+1), b i * ⟪e,gradient F (p i)⟫ * φ ⟪e,p i⟫) ≤
      ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  have hh (s : ℝ) : 0 ≤ s*φ s := by
    rcases le_total 0 s with hs|hs
    · exact mul_nonneg hs (hφ₀.symm.trans_le (hφ hs))
    exact mul_nonneg_of_nonpos_of_nonpos hs ((hφ hs).trans_eq hφ₀)
  refine (gradient_test F p b a hl hℓ ha he hφ hh).trans (sum_le_sum fun i _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hφ₁ _).trans
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [he,one_mul]))) (norm_nonneg _)

theorem positive_part {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ range (n+1), b i * ⟪e,gradient F (p i)⟫ * max 0 (⟪e,p i⟫-t)) ≤
      ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  refine gradient_bounded F p b a hl hℓ ha he (φ := fun s => max 0 (s-t))
    (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h t))
    (max_eq_left (sub_nonpos.mpr ht)) ?_
  intro s
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) ((sub_le_self s ht).trans (le_abs_self _))

theorem capped {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    (∑ i ∈ range (n+1), b i * ⟪e,gradient F (p i)⟫ * min d (max 0 (⟪e,p i⟫-t))) ≤
      ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  refine gradient_bounded F p b a hl hℓ ha he (φ := fun s => min d (max 0 (s-t)))
    (fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h t))) ?_ ?_
  · rw [max_eq_left (sub_nonpos.mpr ht),min_eq_right hd]
  intro s
  rw [abs_of_nonneg (le_min hd (le_max_left _ _))]
  exact (min_le_right _ _).trans
    (max_le (abs_nonneg _) ((sub_le_self s ht).trans (le_abs_self _)))

end UniqueCFT.Rigidity.Velocity
end
