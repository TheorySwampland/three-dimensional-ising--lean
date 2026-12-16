module

public import UniqueCFT.Lattice.Signed.Prediction
public import UniqueCFT.Lattice.Signed.Centered
public import UniqueCFT.Lattice.Signed.Sinh
import Mathlib.Tactic.Ring

/-! Projecting to two separating shells and removing the two
constant parts. The rescaling identity remains exact when a predictor
has bound zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory
open Entropy.Transfer (Separates)
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid

variable {ν : CriticalState} {A B W T : Finset Site}
    {F H : SpinConfiguration → ℝ} {K L : ℝ}

def scaledRecord (ν : CriticalState) (A W : Finset Site) (F : SpinConfiguration → ℝ)
    (K : ℝ) (σ : SpinConfiguration) : ℝ :=
  (recordPrediction ν.val A W F σ - ∫ τ, F τ ∂ν.val.toMeasure) / K

def PredictableAt (ν : CriticalState) (A W : Finset Site) (F : SpinConfiguration → ℝ)
    (K : ℝ) : Prop :=
  ∀ σ, |recordPrediction ν.val A W F σ - ∫ τ, F τ ∂ν.val.toMeasure| ≤ K

namespace PredictableAt

variable (h : PredictableAt ν A W F K)
include h

theorem unit (σ : SpinConfiguration) : |scaledRecord ν A W F K σ| ≤ 1 := by
  rw [scaledRecord, abs_div]
  rcases ((abs_nonneg _).trans (h σ)).eq_or_lt with hz | hp
  · rw [← hz, abs_zero, div_zero]
    exact zero_le_one
  rw [abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact h σ

theorem restore (σ : SpinConfiguration) :
    K * scaledRecord ν A W F K σ =
      recordPrediction ν.val A W F σ - ∫ τ, F τ ∂ν.val.toMeasure := by
  unfold scaledRecord
  by_cases hK : K = 0
  · rw [hK, zero_mul]
    exact (abs_nonpos_iff.mp ((h σ).trans_eq hK)).symm
  exact mul_div_cancel₀ _ hK

end PredictableAt

theorem scaledRecord_local (ν : CriticalState) (A W : Finset Site)
    (F : SpinConfiguration → ℝ) (K : ℝ) : SpinLocal W (scaledRecord ν A W F K) := by
  intro σ τ he
  rw [scaledRecord, scaledRecord, recordPrediction_local ν.val A W F σ τ he]

private theorem recover_left (h : PredictableAt ν A W F K) (hh : SpinLocal B H) :
    spinCov ν (recordPrediction ν.val A W F) H = K * spinCov ν (scaledRecord ν A W F K) H := by
  let c := ∫ τ, F τ ∂ν.val.toMeasure
  let Y := recordPrediction ν.val A W F
  have hy := recordPrediction_local ν.val A W F
  have e (σ : SpinConfiguration) : K * (scaledRecord ν A W F K σ * H σ) =
      Y σ * H σ - c * H σ := by
    rw [← mul_assoc, h.restore, sub_mul]
  have h₁ : Integrable (fun σ => c * H σ) ν.val.toMeasure :=
    (hh.integrable ν.val).const_mul c
  rw [spinCov, spinCov, mul_sub, ← mul_assoc K, ← integral_const_mul K,
    ← integral_const_mul K]
  simp only [e, h.restore]
  rw [integral_sub ((hy.product hh).integrable ν.val) h₁, integral_const_mul c,
    integral_sub (hy.integrable ν.val) (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul, c]
  ring

theorem spinCov_scaled (hi : Separates ν.val A W B) (ho : Separates ν.val W T B)
    (hf : SpinLocal A F) (hh : SpinLocal B H)
    (h : PredictableAt ν A W F K) (g : PredictableAt ν B T H L) :
    spinCov ν F H = (K * L) * spinCov ν (scaledRecord ν A W F K) (scaledRecord ν B T H L) := by
  have hx := scaledRecord_local ν A W F K
  rw [← spinCov_predict_left ν hi hf hh, recover_left h hh, ← spinCov_predict_right ν ho hx hh,
    spinCov_symm ν _ (recordPrediction ν.val B T H), recover_left g hx,
    spinCov_symm ν (scaledRecord ν B T H L), mul_assoc]

theorem spinCov_shift (ν : CriticalState) (d : Site) (hf : SpinLocal A F) (hh : SpinLocal B H) :
    spinCov ν (shiftReading d F) (shiftReading d H) = spinCov ν F H := by
  rw [spinCov, spinCov, hf.integral_translate, hh.integral_translate]
  exact congrArg (· - _) ((hf.product hh).integral_translate ν d)

end UniqueCFT.Mixing
end
