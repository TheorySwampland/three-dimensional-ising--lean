module

public import UniqueCFT.Selection.Kernel.RadiusSeries
public import UniqueCFT.Selection.Kernel.Radius
import Mathlib.Tactic.FieldSimp

/-! A single random starting radius controls both dyadic tails.
No comparison of the values of an arbitrary measurable fee at nearby
radii is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real

variable {α B : ℝ} {G : ℝ → ℝ}

theorem dyadic_weight (α : ℝ) (n : ℕ) {d : ℝ}
    (hd : |log d| = log (2^n)) :
    (1/2:ℝ)^n * shiftCost α d = tailRatio α ^ n := by
  have he : shiftCost α d = shiftCost α (2^n) := by
    rw [shiftCost,shiftCost,hd,abs_of_nonneg (log_nonneg
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)))]
  rw [he,shiftCost_large α (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)),
    ← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num),tailRatio,div_pow,div_pow,one_pow]
  ring

theorem Budget.dyadic (h : Budget α B G) (ha : α < 1) (d : ℕ → ℝ)
    (hd : ∀ n, |log (d n)| = log (2^n)) :
    ∀ᵐ s : ℝ, Summable fun n : ℕ => G (log (d n)+s) / 2^n := by
  have ht (n : ℕ) : Budget α (tailRatio α ^ n * B)
      (fun s => (1/2:ℝ)^n * shifted G (d n) s) := by
    have hi := h.shift (d n)
    rw [← dyadic_weight α n (hd n),mul_assoc]
    exact (hi.mean.scale (by positivity)).budget h.positive
      (measurable_const.mul hi.measurable) (fun _ => mul_nonneg (by positivity) (hi.nonneg _))
  have he := (Budget.series ht ((hasSum_geometric_of_lt_one
    (tailRatio_pos _).le (tailRatio_lt ha)).mul_right B)).1
  filter_upwards [he] with s hs
  exact hs.congr fun n => by rw [shifted,div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm]

theorem Budget.dyadic_radii (h : Budget α B G) (ha : α < 1) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      (Summable fun n : ℕ => G (log (2^n*r)) / 2^n) ∧
      (Summable fun n : ℕ => G (log (r/2^n)) / 2^n) := by
  have ha₁ : ∀ n : ℕ, |log (2^n)| = log (2^n) :=
    fun n => abs_of_nonneg (log_nonneg (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)))
  have ha₂ : ∀ n : ℕ, |log ((2^n)⁻¹)| = log (2^n) :=
    fun n => by rw [log_inv,abs_neg,ha₁]
  apply ae_exp_iff.mp
  filter_upwards [h.dyadic ha _ ha₁,h.dyadic ha _ ha₂] with s h₁ h₂
  constructor
  · exact h₁.congr fun n => by rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
  · exact h₂.congr fun n => by
      rw [show exp s / 2^n = (2^n)⁻¹ * exp s by rw [div_eq_inv_mul],log_mul (by positivity) (exp_pos _).ne',log_exp]

end UniqueCFT.Selection.FiniteArm
end
