module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A gradient power estimate yields an exponent strictly below one.
The choice (n+1)/(n+2) also covers the nonsingular case n = 0. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter
open scoped Topology

variable {X : Type*} {f m : X → ℝ} {C : ℝ} {n : ℕ}

theorem gradient_exponent {l : Filter X} (hC : 0 < C) (hf : ∀ᶠ x in l, f x ≤ 1)
    (hm : ∀ x, 0 ≤ m x) (hp : ∀ᶠ x in l, |f x| ^ n ≤ C*m x^(n+1)) :
    ∃ c θ : ℝ, 0 < c ∧ 1/2 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ x in l, 0 < f x → c*(f x)^θ ≤ m x := by
  let θ := ((n:ℝ)+1)/((n:ℝ)+2)
  have hd : 0 < (n:ℝ)+2 := by positivity
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have he : (n:ℝ) ≤ θ*↑(n+1 : ℕ) := by
    unfold θ
    rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only
  refine ⟨(C+1)⁻¹,θ,by positivity,(le_div_iff₀ hd).mpr (by linarith only [hn]),
    (div_lt_one hd).mpr (by linarith only),?_⟩
  filter_upwards [hf,hp] with x hx h
  intro hv
  have h₁ : 1 ≤ C+1 := le_add_of_nonneg_left hC.le
  have h₂ : C ≤ (C+1)^(n+1) :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ h₁ (Nat.succ_ne_zero _))
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (mul_nonneg (by positivity) (hm _))
  rw [mul_pow,← Real.rpow_mul_natCast hv.le]
  rw [abs_of_pos hv] at h
  refine (Real.rpow_le_rpow_of_exponent_ge hv hx he).trans ?_
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (hm _) _))

end UniqueCFT.Rigidity.Arc
end
