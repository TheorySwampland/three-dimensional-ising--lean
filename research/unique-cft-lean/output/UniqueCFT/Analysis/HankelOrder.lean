module

public import UniqueCFT.Analysis.RadialAverage
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A positive Hankel kernel cannot vanish at a single positive time
without vanishing on the entire positive axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set
open scoped Topology

variable {F : ℝ → ℝ}

theorem HankelPositive.nonneg (hf : HankelPositive F) {t : ℝ} (ht : 0 < t) :
    0 ≤ F t := by
  simpa [Fin.sum_univ_one, add_halves] using
    hf 1 (fun _ => t / 2) (fun _ => 1) (fun _ => half_pos ht)

/-- A zero diagonal entry forces the corresponding row to vanish. -/
theorem HankelPositive.zero_above_half (hf : HankelPositive F) {s t : ℝ}
    (hs : 0 < s) (hz : F s = 0) (ht : s / 2 < t) : F t = 0 := by
  have htime : ∀ i, 0 < (![s / 2, t - s / 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact half_pos hs
    · exact sub_pos.mpr ht
  have hq (u : ℝ) : 0 ≤ 2 * u * F t + F (t - s / 2 + (t - s / 2)) := by
    have h := hf 2 _ ![u, (1 : ℝ)] htime
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_halves, hz, add_sub_cancel, sub_add_cancel, mul_zero,
      zero_add, one_mul, mul_one] at h
    linarith
  by_contra hn
  let q := F (t - s / 2 + (t - s / 2))
  have h := hq (-(q + 1) / (2 * F t))
  have he : 2 * (-(q + 1) / (2 * F t)) * F t = -(q + 1) := by field_simp
  rw [he] at h
  change 0 ≤ -(q + 1) + q at h
  linarith

/-- Iterating the zero-row implication reaches every positive time. -/
theorem HankelPositive.eq_zero_of_zero (hf : HankelPositive F) {s : ℝ}
    (hs : 0 < s) (hz : F s = 0) {t : ℝ} (ht : 0 < t) : F t = 0 := by
  have hall (n : ℕ) : F ((3 / 4 : ℝ) ^ n * s) = 0 := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have hp : 0 < (3 / 4 : ℝ) ^ n * s := by positivity
      apply hf.zero_above_half hp ih
      rw [pow_succ]
      linarith
  have hlim : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n * s) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/4 : ℝ))
        (by norm_num)).mul_const s
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const ht).exists
  exact hf.zero_above_half (by positivity) (hall n) (by linarith)

/-- If the negative derivative is a positive Hankel kernel, the primitive
is either strictly decreasing or constant throughout the positive axis. -/
theorem strictAntiOn_or_constant_of_hankel
    (hd : DifferentiableOn ℝ F (Ioi 0))
    (hh : HankelPositive (fun t => -deriv F t)) :
    StrictAntiOn F (Ioi 0) ∨ ∃ C : ℝ, ∀ t : ℝ, 0 < t → F t = C := by
  by_cases h : ∃ t : ℝ, 0 < t ∧ -deriv F t = 0
  · obtain ⟨t, ht, hz⟩ := h
    right
    apply isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hd
    intro x hx
    exact neg_eq_zero.mp (hh.eq_zero_of_zero ht hz hx)
  · left
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) hd.continuousOn
    intro x hx
    have hx' : 0 < x := interior_subset hx
    exact neg_pos.mp (lt_of_le_of_ne (hh.nonneg hx') fun e => h ⟨x, hx', e.symm⟩)

end UniqueCFT
end
