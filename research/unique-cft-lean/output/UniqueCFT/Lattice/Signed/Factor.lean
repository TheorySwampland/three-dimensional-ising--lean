module

public import UniqueCFT.Lattice.Signed.Prediction
public import UniqueCFT.Lattice.Signed.Centered
public import UniqueCFT.Lattice.Report.Projection
import Mathlib.Tactic.Ring

/-! Factor the full covariance through the entire finite separating
table. The normalization uses the marginal probability of each
separating pattern, with no loss depending on the size of the table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory
open Entropy.Transfer (Separates sum_pattern)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem centered_sum {I : Type*} [Fintype I] {p x y : I → ℝ} {a b : ℝ}
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (ha : ∑ i, p i * x i = a) (hb : ∑ i, p i * y i = b) :
    (∑ i, p i * (x i * y i)) - a * b =
      ∑ i, ((x i - a) * p i) * ((y i - b) * p i) / p i := by
  have he (i : I) : ((x i - a) * p i) * ((y i - b) * p i) / p i =
      p i * (x i * y i) - b * (p i * x i) - a * (p i * y i) + (a * b) * p i := by
    rw [div_eq_iff (hp i).ne']
    ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hb, ht]
  ring

variable (ν : CriticalState) {A B W : Finset Site} {F H : SpinConfiguration → ℝ}

private theorem mass_sum_eq (W : Finset Site) (g : Pattern W → ℝ) :
    ∑ w : Pattern W, ν.val.toMeasure.real (cylinder w) * g w =
      ∫ σ, g (readPattern W σ) ∂ν.val.toMeasure :=
  Report.micro_mean ν W g

theorem shell_factorization (hsep : Separates ν.val A W B)
    (hf : SpinLocal A F) (hh : SpinLocal B H) :
    (∫ σ, F σ * H σ ∂ν.val.toMeasure) =
    ∑ w : Pattern W, ν.val.toMeasure.real (cylinder w) *
      (recordMean ν.val A W F w * recordMean ν.val B W H w) := by
  rw [mass_sum_eq ν W (fun w => recordMean ν.val A W F w * recordMean ν.val B W H w),
    ← recordPrediction_separated ν hsep hf hh]
  have h := recordPrediction_pair ν.val hh (recordPrediction_local ν.val A W F)
  simp only [mul_comm _ (recordPrediction ν.val A W F _)] at h
  exact h.symm

theorem spinCov_shell (hsep : Separates ν.val A W B)
    (hf : SpinLocal A F) (hh : SpinLocal B H) :
    spinCov ν F H = ∑ w : Pattern W,
      spinCov ν F (patternInd w) * spinCov ν (patternInd w) H /
        ν.val.toMeasure.real (cylinder w) := by
  conv_lhs => unfold spinCov; rw [shell_factorization ν hsep hf hh]
  simp only [spinCov_pattern_right ν hf, spinCov_pattern_left ν hh]
  exact centered_sum (p := fun w : Pattern W => ν.val.toMeasure.real (cylinder w))
    (x := recordMean ν.val A W F) (y := recordMean ν.val B W H)
    (Report.pattern_positive ν) (sum_pattern ν.val W)
    ((mass_sum_eq ν W _).trans (recordPrediction_mean ν W hf))
    ((mass_sum_eq ν W _).trans (recordPrediction_mean ν W hh))

end UniqueCFT.Mixing
end
