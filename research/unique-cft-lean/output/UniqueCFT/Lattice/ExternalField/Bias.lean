module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
A uniform bound on a difference of spin means gives a sharp bound on
the odds ratio. Bias the auxiliary spin until the upper mean matches
the reference mean. Only one application of the difference bound is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

/-- Mean of a sign with unnormalized weights `a` and `b`. -/
def bias (a b : ℝ) : ℝ := (a - b) / (a + b)

theorem bias_le_bias_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    bias a b ≤ bias c d ↔ a * d ≤ c * b := by
  rw [bias, bias, div_le_div_iff₀ (add_pos ha hb) (add_pos hc hd)]
  constructor <;> intro h <;> linarith only [h]

theorem bias_swap (a b : ℝ) : bias b a = -bias a b := by
  rw [bias, bias, add_comm b, ← neg_div, neg_sub]

/-- A comparison of mean differences for every auxiliary field implies a
comparison of odds ratios. The reference table has rows `(p, n)`, `(n, p)`. -/
theorem odds_le_of_bias_gap {a b c d p n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hn : 0 < n)
    (h : ∀ t : ℝ, bias (Real.exp t * a) (Real.exp (-t) * b) -
                    bias (Real.exp t * c) (Real.exp (-t) * d) ≤
                  bias p n - -bias p n) :
    a * d / (b * c) ≤ p * p / (n * n) := by
  let t := Real.log (p * b / (a * n)) / 2
  have ht : Real.exp t * a * n = p * (Real.exp (-t) * b) := by
    have he : Real.exp t * Real.exp t = p * b / (a * n) := by
      rw [← Real.exp_add, show t + t = Real.log (p * b / (a * n)) by dsimp [t]; ring]
      exact Real.exp_log (div_pos (mul_pos hp hb) (mul_pos ha hn))
    rw [Real.exp_neg]
    have hpos := Real.exp_pos t
    field_simp
    linear_combination (eq_div_iff (mul_pos ha hn).ne').mp he
  have hm : bias (Real.exp t * a) (Real.exp (-t) * b) = bias p n :=
    le_antisymm
      ((bias_le_bias_iff (mul_pos (Real.exp_pos _) ha) (mul_pos (Real.exp_pos _) hb) hp hn).mpr ht.le)
      ((bias_le_bias_iff hp hn (mul_pos (Real.exp_pos _) ha) (mul_pos (Real.exp_pos _) hb)).mpr ht.ge)
  have hlow : bias n p ≤ bias (Real.exp t * c) (Real.exp (-t) * d) := by
    have hh := h t
    rw [hm] at hh
    rw [bias_swap]
    linarith only [hh]
  have hs := (bias_le_bias_iff hn hp (mul_pos (Real.exp_pos _) hc)
    (mul_pos (Real.exp_pos _) hd)).mp hlow
  rw [div_le_div_iff₀ (mul_pos hb hc) (mul_pos hn hn)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t))
  calc
    _ = (a * n) * (n * (Real.exp (-t) * d)) := by ring
    _ ≤ (a * n) * (Real.exp t * c * p) := mul_le_mul_of_nonneg_left hs (mul_pos ha hn).le
    _ = Real.exp (-t) * (p * p * (b * c)) := by linear_combination c * p * ht

end UniqueCFT.Mixing
end
