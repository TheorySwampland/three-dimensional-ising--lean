module

public import UniqueCFT.Lattice.Report.Forget
public import UniqueCFT.Lattice.Report.Collar.Pins
import Mathlib.Tactic.Linarith

/-! Conditional means on a finite spin partition. The estimate charges
only cells of positive mass. In particular two compared exterior
histories need not assign the same support to the revealed pattern. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder measurableSet_cylinder)
open Collar (givenPins)
open scoped Classical

variable (ν : CriticalState) {A B S : Finset Site}
  {X Y f : SpinConfiguration → ℝ} {δ ε : ℝ}

theorem pin_numerator_le (a : Pattern A) (lx : SpinLocal B X) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |f σ| ≤ 1) :
    |∫ σ in cylinder a, X σ * f σ ∂ν.val.toMeasure| ≤
      ∫ σ in cylinder a, X σ ∂ν.val.toMeasure := by
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (((lx.product lf).integrable ν.val).integrableOn.abs)
    (lx.integrable ν.val).integrableOn ?_
  intro σ
  dsimp only
  rw [abs_mul, abs_of_nonneg (hx σ)]
  exact mul_le_of_le_one_right (hx _) (hf _)

theorem givenPins_le (a : Pattern A) (lx : SpinLocal B X) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |f σ| ≤ 1) :
    |givenPins ν a X f| ≤ 1 := by
  have h := pin_numerator_le ν a lx lf hx hf
  unfold givenPins
  rw [abs_div, abs_of_nonneg ((abs_nonneg _).trans h)]
  exact div_le_one_of_le₀ h ((abs_nonneg _).trans h)

/-- Compare a test with a bounded table of its proposed conditional
means. Null cells cost nothing, including when the two histories differ. -/
theorem weightedMean_pins (lx : SpinLocal B X) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure)
    (g : Pattern A → ℝ)
    (he : ∀ a, 0 < (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) →
      |givenPins ν a X f - g a| ≤ ε) :
    |weightedMean ν X f - weightedMean ν X (g ∘ readPattern A)| ≤ ε := by
  have lg : SpinLocal A (g ∘ readPattern A) :=
    fun σ τ h => congrArg g (Transfer.reads_pattern A σ τ h)
  rw [weightedMean, weightedMean, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← sum_pattern_integrals ν A ((lx.product lf).integrable ν.val),
    ← sum_pattern_integrals ν A ((lx.product lg).integrable ν.val),
    ← sum_pattern_integrals ν A (lx.integrable ν.val), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [setIntegral_congr_fun (measurableSet_cylinder a)
    (f := fun σ => X σ * (g ∘ readPattern A) σ) (g := fun σ => X σ * g a)
    (fun _ h => congrArg (fun b => _ * g b) h), integral_mul_const]
  let d := ∫ σ in cylinder a, X σ ∂ν.val.toMeasure
  let n := ∫ σ in cylinder a, X σ * f σ ∂ν.val.toMeasure
  have h : |n| ≤ d := pin_numerator_le ν a lx lf hx hf
  change |n - d * g a| ≤ ε * d
  rcases ((abs_nonneg _).trans h).eq_or_lt with hz | hd
  · have hn : n = 0 := abs_nonpos_iff.mp (h.trans hz.ge)
    rw [hn, ← hz, zero_mul, sub_zero, abs_zero, mul_zero]
  have hh : |n / d - g a| ≤ ε := he _ hd
  have heq : n - d * g a = (n / d - g a) * d := by
    rw [sub_mul, div_mul_cancel₀ _ hd.ne', mul_comm (g a)]
  rw [heq, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_right hh hd.le

theorem weightedMean_reveal (lx : SpinLocal B X) (ly : SpinLocal B Y) (lf : SpinLocal S f)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ) (hf : ∀ σ, |f σ| ≤ 1)
    (hp : 0 < ∫ σ, X σ ∂ν.val.toMeasure) (hq : 0 < ∫ σ, Y σ ∂ν.val.toMeasure)
    (he : 0 ≤ ε)
    (hread : ∀ g, SpinLocal A g → (∀ σ, |g σ| ≤ 1) →
      |weightedMean ν X g - weightedMean ν Y g| ≤ δ)
    (hpin : ∀ a : Pattern A, 0 < (∫ σ in cylinder a, X σ ∂ν.val.toMeasure) →
      0 < (∫ σ in cylinder a, Y σ ∂ν.val.toMeasure) →
      |givenPins ν a X f - givenPins ν a Y f| ≤ ε) :
    |weightedMean ν X f - weightedMean ν Y f| ≤ δ + ε := by
  let g := fun a : Pattern A => if 0 < (∫ σ in cylinder a, X σ ∂ν.val.toMeasure)
    then givenPins ν a X f else givenPins ν a Y f
  have hg (a) : |g a| ≤ 1 := by
    unfold g
    split
    · exact givenPins_le ν a lx lf hx hf
    · exact givenPins_le ν a ly lf hy hf
  have h₁ := weightedMean_pins ν lx lf hx hf hp g (ε := 0) (fun a ha => by simp [g, ha])
  have h₂ := weightedMean_pins ν ly lf hy hf hq g (ε := ε) (by
    intro a ha
    unfold g
    split_ifs with h
    · rw [abs_sub_comm]
      exact hpin a h ha
    simpa using he)
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp h₁)]
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add (hread _
    (fun σ τ h => congrArg g (Transfer.reads_pattern A σ τ h)) (fun σ => hg _)) h₂)

end UniqueCFT.Report
end
