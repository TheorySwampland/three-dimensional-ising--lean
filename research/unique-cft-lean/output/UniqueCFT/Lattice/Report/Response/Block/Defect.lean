module

public import UniqueCFT.Lattice.Report.Response.Block.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact split of a block-reading error into a translated residual
and the replacement of the test by its cell-center value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Seam (cell)

/-- Magnetic strength in the fine-scale two-point unit. -/
def coefficient (ν : CriticalState) (L : Functional) (s : ℕ) (F : SpinConfiguration → ℝ) :=
  arm ν s * L F

/-- Error of predicting a larger magnetic window from the fine readings. -/
def defect (ν : CriticalState) (L : Functional) (s n : ℕ) (f : RealTest)
    (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  coarseFactor ν s n * sample s (cell n 0) (weight n f) F σ -
    coefficient ν L s F * field ν (s*n) f σ

variable {ν : CriticalState} {s n : ℕ} {A r M K θ : ℝ} {f : RealTest}
    {L : Functional} {F : SpinConfiguration → ℝ}

theorem sample_mean (ν : CriticalState) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (σ : SpinConfiguration) :
    coarseFactor ν s n * sample s (cell n 0) (weight n f) (cellMean s) σ =
      arm ν s * (field ν (s*n) f σ + meshError ν s n f σ) := by
  rw [panel_sum hs,field_eq ν hs hn hr hf,meshError,← mul_add,← Finset.sum_add_distrib]
  have he (x : Site) : weight (s*n) f x * spinValue σ x + weightError s n f x * spinValue σ x =
      weight n f (owner s x) * spinValue σ x := by unfold weightError; ring
  simp only [he,coarseFactor,Nat.cast_mul]
  have hp := arm_pos ν (s*n)
  field_simp

theorem sample_residual (L : Functional) (s : ℕ) (S : Finset Site) (w : Site → ℝ)
    (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    sample s S w (residual L s F) σ =
      sample s S w F σ - L F * sample s S w (cellMean s) σ := by
  simp only [sample,shiftReading,residual_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem defect_split (ν : CriticalState) (L : Functional) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    defect ν L s n f F σ =
      coarseFactor ν s n * sample s (cell n 0) (weight n f) (residual L s F) σ +
        coefficient ν L s F * meshError ν s n f σ := by
  rw [defect,sample_residual,mul_sub,mul_left_comm (coarseFactor ν s n) (L F),
    sample_mean ν hs hn hr hf,coefficient]
  ring

theorem slope_gain (hn : 0 < n) (hθ : θ ≤ 1/2) :
    (1/(2*n : ℝ))^2 ≤ (n:ℝ)^(-θ) := by
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have he : 1/(2*n : ℝ) ≤ 1/(n:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  apply (pow_le_pow_left₀ (by positivity) he 2).trans
  rw [one_div, inv_pow, ← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)

theorem weighted_mesh_second (h : Magnetic ν L K) (ha : WindowBound ν A) (hA : 0 < A)
    (hs : 0 < s) (hn : 0 < n) (hθ : θ ≤ 1/2) (f : RealTest)
    (hF : SpinLocal (box s) F) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    (∫ σ, (coefficient ν L s F * meshError ν s n f σ)^2 ∂ν.val.toMeasure) ≤
      A * (slope f : ℝ)^2 * K^2 * M^2 * (n:ℝ)^(-θ) := by
  have hc : coefficient ν L s F ^ 2 ≤ (K*M)^2 := by
    have h₁ : |coefficient ν L s F| ≤ K*M := by
      rw [coefficient,abs_mul,abs_of_pos (arm_pos ν s),mul_comm]
      exact coefficient_bound h hs hF hM he
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  simp only [mul_pow,integral_const_mul]
  have h₁ := meshError_second ha hs hn f
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (slope_gain hn hθ) (sq_nonneg _)) hA.le)
  exact (mul_le_mul hc h₂ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end UniqueCFT.Report.Response.Block
end
