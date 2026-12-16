module

public import UniqueCFT.Selection.FiniteArm.Absorption
import Mathlib.Tactic.Positivity

/-!
# The guarded length and the three error powers

A single auxiliary length is rounded to a power of one quarter while
the pulse step stays positive. The short edits, the long cap tail and
the long edits share a positive error exponent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter
open scoped Topology

variable {α l ε : ℝ}

/-- A fixed-step guard, rounded up on a base-four grid. -/
structure Guard (l ε : ℝ) : Prop where
  form : ∃ m : ℕ, ε = (1/4 : ℝ)^m
  lower : l ^ (1/8 : ℝ) ≤ ε
  upper : ε < 4 * l ^ (1/8 : ℝ)

theorem exists_guard (hl : 0 < l) (hl' : l ≤ 1) : ∃ ε, Guard l ε := by
  obtain ⟨m, hx, hy⟩ := exists_nat_pow_near_of_lt_one
    (Real.rpow_pos_of_pos hl (1/8)) (Real.rpow_le_one hl.le hl' (by norm_num))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  rw [pow_succ] at hx
  exact ⟨_, ⟨m,rfl⟩, hy, by linarith only [hx]⟩

theorem Guard.pos (h : Guard l ε) : 0 < ε := by
  obtain ⟨m,rfl⟩ := h.form
  positivity

theorem Guard.le_one (h : Guard l ε) : ε ≤ 1 := by
  obtain ⟨m,rfl⟩ := h.form
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem guard_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ ε : ℝ, Guard (dyadic n) ε → ε < c := by
  have ht := (dyadic_tendsto.rpow_const (p := 1/8) (Or.inr (by norm_num))).const_mul 4
  rw [Real.zero_rpow (by norm_num), mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hc] with n hn
  exact fun _ h => h.upper.trans hn

/-- The rescaled cap and speed parameters realizing the prescribed loss. -/
theorem Guard.parameters (h : Guard l ε) :
    let τ := ε / 4
    let η := ε / (2 - ε)
    0 < τ ∧ 0 < η ∧ ε / 2 ≤ η ∧ η ≤ ε ∧ (1 - 2 * τ) * (1 - η) = 1 - ε := by
  have he := h.pos
  have hl := h.le_one
  have hd : 0 < 2 - ε := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left he.le hd (sub_le_self _ he.le)
  · exact div_le_self he.le (by linarith)
  · field_simp
    ring

def exponent (α : ℝ) : ℝ := (1 - α) / 16

theorem exponent_pos (hα : α < 1/4) : 0 < exponent α := by
  unfold exponent
  linarith

theorem Guard.short (h : Guard l ε) (hα : 0 < α) (hα' : α < 1/4)
    (hl : 0 < l) (hl' : l ≤ 1) :
    l ^ (1-α) * ε ^ (-1-α) ≤ l ^ exponent α := by
  calc
    _ ≤ l ^ (1-α) * (l ^ (1/8 : ℝ)) ^ (-1-α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) h.lower (by linarith)) (by positivity)
    _ = l ^ ((1-α) + (1/8) * (-1-α)) := by
      rw [Real.rpow_add hl, Real.rpow_mul hl.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hl hl' (by unfold exponent; linarith)

theorem Guard.tail (h : Guard l ε) (hα' : α < 1/4) (hl : 0 < l) :
    ε ^ ((1-α)/2) ≤ (4 : ℝ) ^ ((1-α)/2) * l ^ exponent α := by
  calc
    _ ≤ (4 * l ^ (1/8 : ℝ)) ^ ((1-α)/2) :=
      Real.rpow_le_rpow h.pos.le h.upper.le (by linarith)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hl.le,
        show (1/8 : ℝ)*((1-α)/2) = exponent α by unfold exponent; ring]

theorem Guard.long (h : Guard l ε) (hα : 0 < α) (hα' : α < 1/4)
    (hl : 0 < l) (hl' : l ≤ 1) :
    l ^ 2 * ε ^ (-1-α) ≤ l ^ exponent α := by
  have he : l ^ 2 ≤ l ^ (1-α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by push_cast; linarith)
  have := h.pos
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (h.short hα hα' hl hl')

end UniqueCFT.Selection.FiniteArm
end
