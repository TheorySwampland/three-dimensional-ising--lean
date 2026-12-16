module

public import UniqueCFT.Selection.FiniteArm.Budget
public import UniqueCFT.Selection.FiniteArm.Guard

/-!
# The three smoothed error estimates

The short-period cost is divided by the actual positive step, while
the two long-cap costs already have rate units. The same exponent
works for all three terms, with constants uniform in the guard.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Real

/-- Integrability and an upper bound at the centered kernel. -/
structure MeanBound (α : ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop where
  integrable : Integrable (fun s => timeKernel α s * f s)
  upper : (∫ s, timeKernel α s * f s) ≤ B

variable {α B c l ε : ℝ} {G : ℝ → ℝ}

theorem MeanBound.add {f g : ℝ → ℝ} {D : ℝ}
    (h : MeanBound α f B) (k : MeanBound α g D) :
    MeanBound α (fun s => f s + g s) (B + D) := by
  constructor
  · simp only [mul_add]
    exact h.integrable.add k.integrable
  · simp only [mul_add]
    rw [integral_add h.integrable k.integrable]
    exact add_le_add h.upper k.upper

theorem MeanBound.scale {f : ℝ → ℝ} (h : MeanBound α f B) (hc : 0 ≤ c) :
    MeanBound α (fun s => c * f s) (c * B) := by
  constructor
  · simp only [mul_left_comm (timeKernel α _)]
    exact h.integrable.const_mul c
  · simp only [mul_left_comm (timeKernel α _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.upper hc

theorem MeanBound.mono {f : ℝ → ℝ} {D : ℝ}
    (h : MeanBound α f B) (he : B ≤ D) : MeanBound α f D :=
  ⟨h.integrable, h.upper.trans he⟩

private theorem neg_power (hε : 0 < ε) :
    ε ^ (-1 - α) = ε⁻¹ * ε ^ (-α) := by
  rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_neg hε.le, Real.rpow_one]

theorem Budget.short_error (h : Budget α B G) (hα : α < 1/4) (hc : 0 < c)
    (hl : 0 < l) (hl' : l ≤ 1) (he : Guard l ε) :
    MeanBound α (fun s => (l/ε) * shifted G (c*(ε*l)) s)
      (shiftCost α c * B * l ^ exponent α) := by
  have hε := he.pos
  have hεl : ε * l ≤ 1 := (mul_le_of_le_one_right he.pos.le hl').trans he.le_one
  have hbase : MeanBound α (shifted G (c*(ε*l)))
      (shiftCost α c * B * (ε*l) ^ (-α)) :=
    ⟨h.integrable_shifted _, h.small_shift hc (mul_pos hε hl) hεl⟩
  refine (hbase.scale (div_nonneg hl.le hε.le)).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (he.short h.positive hα hl hl')
    (mul_nonneg (shiftCost_pos _ _).le h.bound_nonneg))
  rw [Real.mul_rpow hε.le hl.le, neg_power hε, sub_eq_add_neg (1 : ℝ) α,
    Real.rpow_add hl, Real.rpow_one, div_eq_mul_inv]
  ring

theorem Budget.long_error (h : Budget α B G) (hα : α < 1/4) (hc : 0 < c)
    (hl : 0 < l) (hl' : l ≤ 1) (he : Guard l ε) :
    MeanBound α (fun s => (l^2/ε) * shifted G (c*ε) s)
      (shiftCost α c * B * l ^ exponent α) := by
  have hbase : MeanBound α (shifted G (c*ε)) (shiftCost α c * B * ε ^ (-α)) :=
    ⟨h.integrable_shifted _, h.small_shift hc he.pos he.le_one⟩
  refine (hbase.scale (div_nonneg (sq_nonneg l) he.pos.le)).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (he.long h.positive hα hl hl')
    (mul_nonneg (shiftCost_pos _ _).le h.bound_nonneg))
  rw [neg_power he.pos, div_eq_mul_inv]
  ring

def tailConstant (α c B : ℝ) :=
  (1 - tailRatio α)⁻¹ * (shiftCost α c * B) * (4 : ℝ)^((1-α)/2)

theorem tailConstant_nonneg (hα : α < 1) (hB : 0 ≤ B) (c : ℝ) :
    0 ≤ tailConstant α c B := by
  have := sub_pos.mpr (tailRatio_lt hα)
  have := shiftCost_pos α c
  unfold tailConstant
  positivity

theorem Budget.tail_error (h : Budget α B G) (hα : α < 1/4) (hc : 0 < c)
    (hl : 0 < l) (he : Guard l ε) :
    MeanBound α (fun s => Real.sqrt ε * capTail G (c * Real.sqrt ε) s)
      (tailConstant α c B * l ^ exponent α) := by
  have hα' : α < 1 := by linarith
  have hr := Real.sqrt_pos.mpr he.pos
  have h1 := Real.sqrt_le_one.mpr he.le_one
  have hq := sub_pos.mpr (tailRatio_lt hα')
  have hc' := shiftCost_pos α c
  have hb := h.bound_nonneg
  obtain ⟨_, hi, hu⟩ := h.capTail_bound hα' (mul_pos hc hr)
  have hbase : MeanBound α (capTail G (c * Real.sqrt ε))
      ((1 - tailRatio α)⁻¹ * (shiftCost α (c * Real.sqrt ε) * B)) := ⟨hi,hu⟩
  refine (hbase.scale hr.le).mono ?_
  have hs : Real.sqrt ε * (Real.sqrt ε) ^ (-α) = ε ^ ((1-α)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he.pos.le, ← Real.rpow_add he.pos,
      show (1:ℝ)/2+(1/2)* -α = (1-α)/2 by ring]
  calc
    _ ≤ Real.sqrt ε * ((1 - tailRatio α)⁻¹ *
        (shiftCost α c * shiftCost α (Real.sqrt ε) * B)) := by
      gcongr
      exact shiftCost_mul h.positive hc hr
    _ = (1 - tailRatio α)⁻¹ * (shiftCost α c * B) * ε ^ ((1-α)/2) := by
      rw [shiftCost_small α hr h1, ← hs]
      ring
    _ ≤ _ := by
      rw [tailConstant, mul_assoc _ ((4 : ℝ)^((1-α)/2))]
      exact mul_le_mul_of_nonneg_left (he.tail hα hl) (by positivity)

end UniqueCFT.Selection.FiniteArm
end
