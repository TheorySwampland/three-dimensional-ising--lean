module

public import UniqueCFT.Lattice.Report.Restart.Vector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform budgets for the two errors in the vector-valued
comparison. Each is arbitrarily small relative to the input
mean-square gap, on all sufficiently large block ratios. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Response Response.Block Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D B ε α C : ℝ} {W V : Allowed P s}

def shiftBudget (W V : Allowed P s) (n : ℕ) (α : ℝ) (f : RealTest) (σ : SpinConfiguration) :=
  (α*factor W n - α*factor V n)^2 * ((n:ℝ)^3 * (2*supBound f)^2) +
    (α*signal W n f σ-α*signal V n f σ)^2

def exchangeBudget (W V : Allowed P s) (n : ℕ) (α C : ℝ) (S : Finset RealTest)
    (σ : SpinConfiguration) :=
  (2*C*(α*factor V n)^2 * (probeMass S)^2)^2 * (n:ℝ)^3 * ∑ i, (gap W V n σ i)^2

theorem shift_integrable (W V : Allowed P s) (n : ℕ) (α : ℝ) (f : RealTest) :
    Integrable (shiftBudget W V n α f) ν.val.toMeasure := by
  unfold shiftBudget
  simp_rw [← mul_sub,mul_pow α]
  exact (integrable_const _).add ((((signal_local W n f).memLp_two ν.val).sub
    ((signal_local V n f).memLp_two ν.val)).integrable_sq.const_mul _)

theorem exchange_integrable (W V : Allowed P s) (n : ℕ) (α C : ℝ) (S : Finset RealTest) :
    Integrable (exchangeBudget W V n α C S) ν.val.toMeasure :=
  (integrable_finsetSum _ (fun i _ => (gap_local W V n i).square.integrable ν.val)).const_mul _

theorem eventually_shift (P : Protocol ν p) (f : RealTest) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → 0 < D → |α| ≤ 2 →
      (∫ σ, shiftBudget W V n α f σ ∂ν.val.toMeasure) ≤ ε * D^2 := by
  obtain ⟨B,hB,h⟩ := eventually_factor P
  have ht : Tendsto (fun n : ℕ => (2*B)^2 * (2*supBound f)^2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_le_const (half_pos he),
    eventually_signal P f (show 0 < ε/8 by positivity)] with n hc hu hs
  intro s W V D α hD hd ha
  have hn := hc.width
  have hb : |α * factor W n - α * factor V n| ≤ 2*B / (n:ℝ)^2 * D := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul ha (hc.change hD hd) (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have h₁ : (α*factor W n - α*factor V n)^2 * ((n:ℝ)^3 * (2*supBound f)^2) ≤ ε/2 * D^2 := by
    rw [← sq_abs (α * factor W n - _)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      (by positivity : 0 ≤ (n:ℝ)^3 * (2*supBound f)^2)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg D))
    exact le_of_eq (by field_simp)
  have hg := (((signal_local W n f).memLp_two ν.val).sub
    ((signal_local V n f).memLp_two ν.val)).integrable_sq
  simp only [Pi.sub_apply] at hg
  have h₂ : α^2 * (∫ σ, (signal W n f σ - signal V n f σ)^2 ∂ν.val.toMeasure) ≤ ε/2 * D^2 := by
    apply (mul_le_mul_of_nonneg_left (hs hD hd) (sq_nonneg α)).trans
    have hα : α^2 ≤ 4 := by
      simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    exact (mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ ε/8 * D^2)).trans_eq (by ring)
  unfold shiftBudget
  simp only [← mul_sub α (signal W n f _),mul_pow α (signal W n f _ - _)]
  rw [integral_add (integrable_const _) (hg.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem eventually_exchange (P : Protocol ν p) (S : Finset RealTest) (hc : 0 ≤ C)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → |α| ≤ 2 →
      (∫ σ, exchangeBudget W V n α C S σ ∂ν.val.toMeasure) ≤ ε * D^2 := by
  obtain ⟨B,hB,h⟩ := eventually_factor P
  have ht : Tendsto (fun n : ℕ =>
      (2*C*(2*B)^2*(probeMass S)^2)^2 / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [h,ht.eventually_le_const he] with n hw hu
  intro s W V D α hD ha
  have hn := hw.width
  have hv : |α*factor V n| ≤ 2*B / (n:ℝ)^2 := by
    rw [abs_mul]
    exact (mul_le_mul ha (hw.bound V) (abs_nonneg _) zero_le_two).trans_eq (by ring)
  unfold exchangeBudget
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hD.total_square n) (by positivity)).trans
  rw [← sq_abs (α * factor V n)]
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by positivity : 0 ≤ 2*C)) (sq_nonneg (probeMass S))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hl 2) (by positivity : 0 ≤ (n:ℝ)^3))
    (by positivity : 0 ≤ (n:ℝ)^3 * D^2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg D))
  exact le_of_eq (by field_simp)

end UniqueCFT.Report.Restart
end
