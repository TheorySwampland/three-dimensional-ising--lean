module

public import UniqueCFT.Lattice.Signed.Pattern
public import UniqueCFT.Lattice.Transfer.Shell
public import UniqueCFT.Lattice.Mixing.GermMoment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Exact projection of an arbitrary signed reading onto a separating
record. These identities work on the infinite critical measure, using
only its finite pattern tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory
open Entropy.Transfer (pair Separates row_pair pair_comm pair_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B W : Finset Site} {F H : SpinConfiguration → ℝ}

theorem recordPrediction_mean (W : Finset Site) (hf : SpinLocal A F) :
    (∫ σ, recordPrediction ν.val A W F σ ∂ν.val.toMeasure) =
      ∫ σ, F σ ∂ν.val.toMeasure := by
  simpa only [mul_one] using recordPrediction_pair ν.val hf
    (show SpinLocal W (fun _ => 1) from fun _ _ _ => rfl)

theorem recordPrediction_abs (W : Finset Site) (hf : SpinLocal A F) :
    (∫ σ, |recordPrediction ν.val A W F σ| ∂ν.val.toMeasure) ≤
      ∫ σ, |F σ| ∂ν.val.toMeasure := by
  refine le_trans ?_ (recordPrediction_mean ν W hf.abs).le
  apply integral_mono ((recordPrediction_local ν.val A W F).abs.integrable ν.val)
    ((recordPrediction_local ν.val A W (fun σ => |F σ|)).integrable ν.val)
  intro σ
  simp only [recordPrediction, recordMean]
  rw [abs_div, abs_of_nonneg measureReal_nonneg]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) measureReal_nonneg
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_of_nonneg (pair_nonneg _ _ _)]

/-- Conditional independence turns projection at the intermediate
record into an exact identity for nonlocal pairings. -/
theorem recordPrediction_separated (hsep : Separates ν.val A W B)
    (hf : SpinLocal A F) (hh : SpinLocal B H) :
    (∫ σ, recordPrediction ν.val A W F σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  have h₁ := pattern_pair_integral ν.val W B
    (fun b w => recordMean ν.val A W F w * H (extendSpin B b))
  have h₂ := pattern_pair_integral ν.val A B
    (fun b a => F (extendSpin A a) * H (extendSpin B b))
  have eF (σ : SpinConfiguration) : F (extendSpin A (readPattern A σ)) = F σ := hf.factor σ
  have eH (σ : SpinConfiguration) : H (extendSpin B (readPattern B σ)) = H σ := hh.factor σ
  simp only [eH] at h₁
  simp only [eF, eH] at h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmark (a : Pattern A) := hsep.markov a b
  simp only [hmark, row_pair, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [recordMean, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem spinCov_predict_left (hsep : Separates ν.val A W B)
    (hf : SpinLocal A F) (hh : SpinLocal B H) :
    spinCov ν (recordPrediction ν.val A W F) H = spinCov ν F H := by
  rw [spinCov, spinCov, recordPrediction_separated ν hsep hf hh, recordPrediction_mean ν W hf]

theorem spinCov_symm (F H : SpinConfiguration → ℝ) : spinCov ν F H = spinCov ν H F := by
  unfold spinCov
  simp only [mul_comm (F _), mul_comm (∫ σ, F σ ∂ν.val.toMeasure)]

theorem spinCov_predict_right (hsep : Separates ν.val A W B)
    (hf : SpinLocal A F) (hh : SpinLocal B H) :
    spinCov ν F (recordPrediction ν.val B W H) = spinCov ν F H := by
  have h' : Separates ν.val B W A := by
    intro b w a
    rw [pair_comm ν.val b w, pair_comm ν.val w a, mul_comm (pair ν.val W B w b),
      ← hsep a w b]
    unfold Entropy.Transfer.triple
    rw [Set.inter_comm (cylinder b)]
  exact (spinCov_symm _ _ _).trans
    ((spinCov_predict_left ν h' hh hf).trans (spinCov_symm _ _ _))

end UniqueCFT.Mixing
end
