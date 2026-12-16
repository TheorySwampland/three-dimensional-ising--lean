module

public import UniqueCFT.Selection.FiniteArm.Series
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothing costs over physical radii

A profile G is written in log-radius coordinates. The exponential kernel
charges a multiplicative shift c by exp(α |log c|). In particular the
dyadic tail of the cap estimate remains summable after smoothing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Real Filter Loop

/-- One integrated estimate on G suffices for all shifted estimates. -/
structure Budget (α B : ℝ) (G : ℝ → ℝ) : Prop where
  positive : 0 < α
  measurable : Measurable G
  nonneg : ∀ s, 0 ≤ G s
  integrable : Weighted α G 0
  bound : smooth α G 0 ≤ B

def shiftCost (α c : ℝ) : ℝ := exp (α * |log c|)

def shifted (G : ℝ → ℝ) (c s : ℝ) := G (log c + s)

theorem shiftCost_pos (α c : ℝ) : 0 < shiftCost α c := exp_pos _

variable {α B c u : ℝ} {G : ℝ → ℝ}

theorem shiftCost_mul (hα : 0 < α) (hc : 0 < c) (hu : 0 < u) :
    shiftCost α (c*u) ≤ shiftCost α c * shiftCost α u := by
  rw [shiftCost, shiftCost, shiftCost, ← exp_add, ← mul_add, log_mul hc.ne' hu.ne']
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le _ _) hα.le)

theorem shiftCost_small (α : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    shiftCost α u = u ^ (-α) := by
  rw [shiftCost, abs_of_nonpos (log_nonpos hu.le hu'), Real.rpow_def_of_pos hu]
  congr 1
  ring

theorem shiftCost_large (α : ℝ) (hu : 1 ≤ u) : shiftCost α u = u ^ α := by
  rw [shiftCost, abs_of_nonneg (log_nonneg hu),
    Real.rpow_def_of_pos (zero_lt_one.trans_le hu), mul_comm]

theorem Budget.bound_nonneg (h : Budget α B G) : 0 ≤ B :=
  (smooth_nonneg h.positive h.nonneg 0).trans h.bound

theorem Budget.integrable_shifted (h : Budget α B G) (c : ℝ) :
    Integrable (fun s => timeKernel α s * shifted G c s) :=
  h.integrable.all h.positive h.measurable _

theorem Budget.shifted_le (h : Budget α B G) (c : ℝ) :
    (∫ s, timeKernel α s * shifted G c s) ≤ shiftCost α c * B := by
  have hu := h.integrable.shift_le h.positive h.measurable h.nonneg
    (le_refl |log c|)
  rw [zero_add] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left h.bound (exp_pos _).le)

theorem Budget.small_shift (h : Budget α B G) (hc : 0 < c) (hu : 0 < u) (hu' : u ≤ 1) :
    (∫ s, timeKernel α s * shifted G (c*u) s) ≤ shiftCost α c * B * u ^ (-α) := by
  refine (h.shifted_le _).trans ?_
  rw [mul_right_comm, ← shiftCost_small α hu hu']
  exact mul_le_mul_of_nonneg_right (shiftCost_mul h.positive hc hu) h.bound_nonneg

/-- Weighted series over successive doubled radii in the long cap. -/
def capTail (G : ℝ → ℝ) (c s : ℝ) :=
  ∑' j : ℕ, (1/2 : ℝ)^j * shifted G (2^j*c) s

def tailRatio (α : ℝ) : ℝ := (2 : ℝ)^α / 2

theorem tailRatio_pos (α : ℝ) : 0 < tailRatio α := by unfold tailRatio; positivity

theorem tailRatio_lt (hα : α < 1) : tailRatio α < 1 := by
  rw [tailRatio, div_lt_one (by norm_num)]
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα).trans_eq
    (Real.rpow_one _)

theorem Budget.capTerm (h : Budget α B G) (hc : 0 < c) (j : ℕ) :
    (∫ s, timeKernel α s * ((1/2 : ℝ)^j * shifted G (2^j*c) s)) ≤
      tailRatio α ^ j * (shiftCost α c * B) := by
  simp_rw [mul_left_comm (timeKernel α _)]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.shifted_le _) (by positivity : 0 ≤ (1/2 : ℝ)^j)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (shiftCost_mul h.positive (by positivity) hc) h.bound_nonneg) (by positivity)).trans_eq ?_
  rw [shiftCost_large α (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num), tailRatio, div_pow, div_pow, one_pow]
  ring

/-- The cap series converges at almost every radius. Its integral is
bounded by the corresponding geometric sum. -/
theorem Budget.capTail_bound (h : Budget α B G) (hα : α < 1) (hc : 0 < c) :
    (∀ᵐ s : ℝ, Summable fun j : ℕ => (1/2 : ℝ)^j * shifted G (2^j*c) s) ∧
    Integrable (fun s => timeKernel α s * capTail G c s) ∧
    (∫ s, timeKernel α s * capTail G c s) ≤
      (1 - tailRatio α)⁻¹ * (shiftCost α c * B) := by
  let f (j : ℕ) (s : ℝ) := timeKernel α s * ((1/2 : ℝ)^j * shifted G (2^j*c) s)
  have hm (j : ℕ) : Measurable (f j) :=
    (measurable_kernel _).mul (measurable_const.mul
      (h.measurable.comp (measurable_const.add measurable_id)))
  have hi (j : ℕ) : Integrable (f j) := by
    simpa only [f, mul_left_comm (timeKernel α _)] using
      (h.integrable_shifted (2^j*c)).const_mul ((1/2 : ℝ)^j)
  have hp (j : ℕ) (s : ℝ) : 0 ≤ f j s :=
    mul_nonneg (timeKernel_nonneg h.positive _) (mul_nonneg (by positivity) (h.nonneg _))
  obtain ⟨hae, hint, hu⟩ := integrate_series hm hi hp (h.capTerm hc)
    ((hasSum_geometric_of_lt_one (tailRatio_pos _).le (tailRatio_lt hα)).mul_right _)
  have he (s : ℝ) : ∑' j, f j s = timeKernel α s * capTail G c s := tsum_mul_left
  simp only [he] at hint hu
  refine ⟨?_,hint,hu⟩
  filter_upwards [hae] with s hs
  have hpos : 0 < timeKernel α s :=
    mul_pos (half_pos h.positive) (exp_pos _)
  simpa only [f, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] using
    hs.mul_left (timeKernel α s)⁻¹

end UniqueCFT.Selection.FiniteArm
end
