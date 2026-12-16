module

public import UniqueCFT.Lattice.Report.Response.PredictionBound
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Tactic.Ring

/-! Centered predictions on a finite separating record. The first
absolute moment is an exact covariance with a sign on the record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {S T A : Finset Site} {F H : SpinConfiguration → ℝ}

theorem covariance_shift (ν : CriticalState) (hf : SpinLocal S F) (hh : SpinLocal T H) (d : Site) :
    spinCov ν (shiftReading d F) (shiftReading d H) = spinCov ν F H := by
  rw [spinCov,spinCov,hf.integral_translate,hh.integral_translate]
  exact congrArg (· - _) ((hf.product hh).integral_translate ν d)

theorem covariance_comm (ν : CriticalState) (F H : SpinConfiguration → ℝ) :
    spinCov ν F H = spinCov ν H F := by
  rw [spinCov,spinCov,mul_comm (∫ σ, F σ ∂ν.val.toMeasure)]
  simp_rw [mul_comm (F _)]

def centeredPrediction (ν : CriticalState) (T A : Finset Site) (H : SpinConfiguration → ℝ)
    (σ : SpinConfiguration) : ℝ :=
  recordPrediction ν.val T A H σ - ∫ τ, H τ ∂ν.val.toMeasure

theorem centered_local (ν : CriticalState) (T A : Finset Site) (H : SpinConfiguration → ℝ) :
    SpinLocal A (centeredPrediction ν T A H) :=
  fun σ τ h => congrArg (· - _) (recordPrediction_local ν.val T A H σ τ h)

theorem centered_mean (ν : CriticalState) (A : Finset Site) (hh : SpinLocal T H) :
    (∫ σ, centeredPrediction ν T A H σ ∂ν.val.toMeasure) = 0 := by
  have ht := recordPrediction_pair ν.val hh (A := A) (H := fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at ht
  unfold centeredPrediction
  rw [integral_sub ((recordPrediction_local ν.val T A H).integrable _)
    (integrable_const _), ht, integral_const,probReal_univ,one_smul,sub_self]

theorem centered_test (ν : CriticalState) (A : Finset Site) (hh : SpinLocal T H) :
    ∃ G : SpinConfiguration → ℝ, SpinLocal A G ∧ (∀ σ, |G σ| = 1) ∧
      size ν (centeredPrediction ν T A H) = spinCov ν H G := by
  let P := centeredPrediction ν T A H
  let G (σ : SpinConfiguration) := if 0 ≤ P σ then (1 : ℝ) else -1
  have hl : SpinLocal A G := by
    intro σ τ h
    unfold G P
    rw [centered_local ν T A H σ τ h]
  refine ⟨G,hl,fun σ => by unfold G; split <;> simp,?_⟩
  have he (σ : SpinConfiguration) : |P σ| = P σ * G σ := by
    unfold G
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  change (∫ σ, |P σ| ∂ν.val.toMeasure) = _
  simp_rw [he,P,centeredPrediction,sub_mul]
  rw [integral_sub (((recordPrediction_local ν.val T A H).mul hl).integrable _)
    ((hl.integrable ν.val).const_mul _), recordPrediction_pair ν.val hh hl, integral_const_mul]
  rfl

theorem covariance_centered (h : Entropy.Transfer.Separates ν.val S A T)
    (hf : SpinLocal S F) (hh : SpinLocal T H) :
    spinCov ν F (centeredPrediction ν T A H) = spinCov ν F H := by
  let P := recordPrediction ν.val S A F
  let Q := recordPrediction ν.val T A H
  have hp : SpinLocal A P := recordPrediction_local _ _ _ _
  have hq : SpinLocal A Q := recordPrediction_local _ _ _ _
  have he : (∫ σ, F σ * Q σ ∂ν.val.toMeasure) = ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
    have h₁ : (∫ σ, P σ * Q σ ∂ν.val.toMeasure) = ∫ σ, P σ * H σ ∂ν.val.toMeasure := by
      simpa only [mul_comm (P _)] using recordPrediction_pair ν.val hh hp
    have h₂ := Collar.cut_predict ν h hf hh (H := fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at h₂
    exact (recordPrediction_pair ν.val hf hq).symm.trans (h₁.trans h₂.symm)
  rw [spinCov, centered_mean ν A hh, mul_zero, sub_zero]
  change (∫ σ, F σ * (Q σ - ∫ τ, H τ ∂ν.val.toMeasure) ∂ν.val.toMeasure) = _
  simp_rw [mul_sub]
  rw [integral_sub ((hf.product hq).integrable _) ((hf.integrable ν.val).mul_const _),
    he,integral_mul_const]
  rfl

end UniqueCFT.Report.Response
end
