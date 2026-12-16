module

public import UniqueCFT.Lattice.Mixing.Germ
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Tactic.Ring

/-!
# Orthogonality of finite-record predictions

All predictions are explicit finite sums on the original spin space.
Their squared norms telescope over nested records. None of the identities
requires the underlying spin law to have full support.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open MeasureTheory Entropy
open Entropy.Transfer (pair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (Site SpinConfiguration)

variable (ν : ProbabilityMeasure SpinConfiguration) {T A B : Finset Site}
  {F H : SpinConfiguration → ℝ}

lemma pattern_pair_integral (T A : Finset Site) (f : Pattern A → Pattern T → ℝ) :
    (∫ σ, f (readPattern A σ) (readPattern T σ) ∂ν.toMeasure) =
      ∑ a, ∑ t, pair ν T A t a * f a t := by
  have h := pattern_triple_integral ν T A ∅ (fun a t _ => f a t)
  simp only [← Finset.sum_mul, triple_row] at h
  exact h

lemma recordMean_mul_mass (T A : Finset Site) (F : SpinConfiguration → ℝ) (a : Pattern A) :
    ν.toMeasure.real (cylinder a) * recordMean ν T A F a =
      ∑ t, pair ν T A t a * F (extendSpin T t) := by
  by_cases hz : ν.toMeasure.real (cylinder a) = 0
  · rw [hz, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have h₀ : pair ν T A t a = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans hz.le) measureReal_nonneg
    rw [h₀, zero_mul]
  · exact mul_div_cancel₀ _ hz

/-- Prediction of a local reading from an arbitrary finite spin record. -/
def recordPrediction (T A : Finset Site) (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  recordMean ν T A F (readPattern A σ)

lemma recordPrediction_local (T A : Finset Site) (F : SpinConfiguration → ℝ) :
    SpinLocal A (recordPrediction ν T A F) := by
  intro σ τ he
  exact congrArg (recordMean ν T A F) (funext fun x => he x.val x.property)

lemma recordPrediction_pair (hf : SpinLocal T F) (hh : SpinLocal A H) :
    (∫ σ, recordPrediction ν T A F σ * H σ ∂ν.toMeasure) =
      ∫ σ, F σ * H σ ∂ν.toMeasure := by
  obtain ⟨h, rfl⟩ := hh.exists_test
  have h₁ := pattern_pair_integral ν T A (fun a _ => recordMean ν T A F a * h a)
  have h₂ := pattern_pair_integral ν T A (fun a t => F (extendSpin T t) * h a)
  have he (σ : SpinConfiguration) : F (extendSpin T (readPattern T σ)) = F σ := hf.factor σ
  simp only [he] at h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc, show (∑ t, pair ν T A t a) =
      ν.toMeasure.real (cylinder a) from Entropy.Transfer.col_pair ν T a,
    recordMean_mul_mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma SpinLocal.square (hf : SpinLocal T F) : SpinLocal T (fun σ => F σ ^ 2) :=
  fun σ τ h => congrArg (· ^ 2) (hf σ τ h)

lemma SpinLocal.sub (hf : SpinLocal T F) (hh : SpinLocal T H) :
    SpinLocal T (fun σ => F σ - H σ) := fun σ τ he => congrArg₂ (· - ·) (hf σ τ he) (hh σ τ he)

/-- The squared norm of the prediction on a finite record. -/
def recordEnergy (T A : Finset Site) (F : SpinConfiguration → ℝ) : ℝ :=
  ∫ σ, recordPrediction ν T A F σ ^ 2 ∂ν.toMeasure

lemma recordPrediction_increment (hf : SpinLocal T F) (hab : A ⊆ B) :
    (∫ σ, (recordPrediction ν T B F σ - recordPrediction ν T A F σ) ^ 2 ∂ν.toMeasure) =
      recordEnergy ν T B F - recordEnergy ν T A F := by
  let G := recordPrediction ν T B F
  let H := recordPrediction ν T A F
  have lg := recordPrediction_local ν T B F
  have lh := recordPrediction_local ν T A F
  have hgh : (∫ σ, G σ * H σ ∂ν.toMeasure) = ∫ σ, H σ ^ 2 ∂ν.toMeasure := by
    simpa only [sq] using
      (recordPrediction_pair ν hf (lh.mono hab)).trans (recordPrediction_pair ν hf lh).symm
  have hdiff : (fun σ => (G σ - H σ) ^ 2) =
      fun σ => (G σ ^ 2 - 2 * (G σ * H σ)) + H σ ^ 2 := by
    funext σ
    ring
  have hi := ((lg.product lh).integrable ν).const_mul 2
  change (∫ σ, (G σ - H σ) ^ 2 ∂ν.toMeasure) =
    (∫ σ, G σ ^ 2 ∂ν.toMeasure) - ∫ σ, H σ ^ 2 ∂ν.toMeasure
  have hj : Integrable (fun σ => G σ ^ 2 - 2 * (G σ * H σ)) ν.toMeasure :=
    (lg.square.integrable ν).sub hi
  rw [hdiff, integral_add hj (lh.square.integrable ν),
    integral_sub (lg.square.integrable ν) hi, integral_const_mul, hgh]
  ring

end UniqueCFT.Mixing

end
