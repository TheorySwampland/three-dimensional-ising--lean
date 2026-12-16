module

public import UniqueCFT.Selection.FiniteArm.Growth

/-!
# The local annulus budget at successive powers of four

At stage j the radius grows by 4^j and the length only by 2^j.
The loss of moment from the logarithmic shift is therefore dominated
by the gain at short relative lengths.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Set Filter MeasureTheory Real

/-- Radius factor x in the compact multiplier interval. -/
def annulus (F : ℝ → ℝ → ℝ) (b : ℝ) (j : ℕ) (x s : ℝ) :=
  shifted (relativeArm F (b/x * dyadic j)) (4^j*x) s

/-- The geometric ratio after applying the shift bound. -/
def annulusRatio (α γ : ℝ) := (4 : ℝ) ^ α * (1/2 : ℝ) ^ (1-γ)

/-- Uniform cost on the multiplier interval, before integration. -/
def annulusCost (α B a b : ℝ) :=
  exp (α * max |log a| |log b|) * ((1 + b/a) * B)

variable {F : ℝ → ℝ → ℝ} {α γ B a b x : ℝ}

theorem annulus_eq (F : ℝ → ℝ → ℝ) (b : ℝ) (j : ℕ) (hx : 0 < x) (s : ℝ) :
    annulus F b j x s = F (4^j*x*exp s) (b*2^j*exp s) := by
  have he : (1/2 : ℝ)^j * 4^j = 2^j := by rw [← mul_pow]; norm_num
  rw [annulus,shifted,relativeArm,exp_add,exp_log (by positivity)]
  congr 1
  rw [dyadic,← he]
  field_simp

theorem annulus_measurable (h : Growth α γ B F) (b : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (annulus F b j)) :=
  h.measurable.comp (((measurable_const.div measurable_fst).mul_const (dyadic j)).prodMk
    ((Real.measurable_log.comp (measurable_fst.const_mul (4^j : ℝ))).add measurable_snd))

theorem annulusRatio_eq (α γ : ℝ) :
    annulusRatio α γ = (2 : ℝ) ^ (2*α-1+γ) := by
  have h₄ : (4:ℝ) ^ α = (2:ℝ) ^ (2*α) := by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  rw [annulusRatio,h₄,one_div,Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem annulusRatio_lt (hγ : 2*α < 1-γ) : annulusRatio α γ < 1 := by
  rw [annulusRatio_eq]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hγ])

private theorem shift_bound (hα : 0 < α) (ha : 0 < a) (hx : x ∈ Icc a b) (j : ℕ) :
    shiftCost α (4^j*x) ≤ ((4:ℝ)^α)^j * exp (α * max |log a| |log b|) := by
  have hx' := ha.trans_le hx.1
  have hh : |log x| ≤ max |log a| |log b| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (Real.log_le_log ha hx.1)),
      (Real.log_le_log hx' hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  refine (shiftCost_mul hα (by positivity) hx').trans ?_
  rw [shiftCost_large α (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ) α, Real.rpow_mul_natCast (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hα.le)) (by positivity)

/-- One annulus, uniformly in its multiplier. -/
theorem Growth.annulus (h : Growth α γ B F) (hγ : 2*α < 1-γ) (ha : 0 < a)
    (hx : x ∈ Icc a b) (j : ℕ) :
    Budget α (annulusRatio α γ ^ j * annulusCost α B a b)
      (FiniteArm.annulus F b j x) := by
  have hα := h.positive
  have hx' := ha.trans_le hx.1
  have hb := hx'.trans_le hx.2
  have h₁ : 1 ≤ 1 + b/a := le_add_of_nonneg_right (by positivity)
  have h₂ : b/x < 1 + b/a :=
    (div_le_div_of_nonneg_left hb.le ha hx.1).trans_lt (by linarith)
  have h₃ := mul_pos (div_pos hb hx') (dyadic_pos j)
  have h₄ := (mul_le_of_le_one_right (div_pos hb hx').le (dyadic_one j)).trans_lt h₂
  have hl : b/x * dyadic j / (1+b/a) ≤ dyadic j := by
    rw [div_le_iff₀ (by positivity),mul_comm (dyadic j)]
    exact mul_le_mul_of_nonneg_right h₂.le (dyadic_pos _).le
  have hs := h.scale h₃ h₁ h₄
  have hB := h.bound_nonneg
  refine (hs.shift (4^j*x)).relax ?_
  calc
    _ ≤ (((4:ℝ)^α)^j * exp (α * max |log a| |log b|)) *
        ((1+b/a) * (B * dyadic j ^ (1-γ))) := by
      exact mul_le_mul (shift_bound hα ha hx j) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by linarith)) hB)
        (by positivity)) hs.bound_nonneg (by positivity)
    _ = _ := by
      rw [annulusRatio,annulusCost,mul_pow,dyadic,
        ← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ) (1-γ),
        Real.rpow_mul_natCast (by norm_num)]
      ring

end UniqueCFT.Selection.FiniteArm
end
