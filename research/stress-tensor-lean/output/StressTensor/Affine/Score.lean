module

public import StressTensor.Affine.Signal
public import StressTensor.Affine.Noise
public import StressTensor.Local.Integral
public import UniqueCFT.Lattice.Mirror.Limit

/-! A finite critical-state report. The model uses every coordinate of
the specified box. A mask affects the observed input only. The score is
first taken at a fixed report, then integrated against the two noises. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Entropy UniqueCFT.Transfer UniqueCFT.Mixing
open UniqueCFT.Observation.Mixture

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ)

/-- Model derivative at a fixed observation in D. -/
def score : Space D → ℝ :=
  Local.score (prior ν D) (signal D b) (direction D b u γ)

theorem score_derivative (y : Space D) :
    HasDerivAt (fun t : ℝ => Real.log (density (prior ν D)
      (signal D b + t • direction D b u γ) y)) (score ν D b u γ y) 0 :=
  Local.hasDerivAt_score _ _ _ (prior_nonneg ν D) (prior_total ν D) y

theorem score_continuous : Continuous (score ν D b u γ) :=
  Local.continuous_score _ _ _ (prior_nonneg ν D) (prior_total ν D)

theorem score_shift (s : Space D) :
    MemLp (fun y => score ν D b u γ (y + s)) 2 (stdGaussian (Space D)) :=
  Local.score_shift_memLp _ _ _ (prior_nonneg ν D) (prior_total ν D) s

theorem score_add (v : Site → Point 2) (δ : Site → ℝ) (y : Space D) :
    score ν D b (u + v) (γ + δ) y = score ν D b u γ y + score ν D b v δ y := by
  simp only [score, direction_add, Local.score_add]

theorem score_smul (c : ℝ) (y : Space D) :
    score ν D b (c • u) (c • γ) y = c * score ν D b u γ y := by
  simp only [score, direction_smul, Local.score_smul]

theorem score_recenter (A : Tensor) (z o : Site) (y : Space D) :
    score ν D b (velocity A o) γ y = score ν D b (velocity A z) γ y +
      score ν D b (fun _ => velocity A o z) 0 y := by
  rw [score, affine_shift D b γ A z o, Local.score_add]
  rfl

/-- Two independent standard Gaussians, with the unobserved coordinates
read from the second one. -/
def report (S : Finset ↥D) (σ : SpinConfiguration) (w : Space D × Space D) : Space D :=
  select S (w.1 + rawSignal D b σ) w.2

/-- The noise-averaged score at a fixed spin pattern. -/
def meanScore (S : Finset ↥D) (σ : SpinConfiguration) : ℝ :=
  ∫ y, score ν D b u γ (y + select S (rawSignal D b σ) 0) ∂stdGaussian (Space D)

theorem meanScore_pair (S : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b u γ S σ =
      ∫ w, score ν D b u γ (report D b S σ w)
        ∂(stdGaussian (Space D)).prod (stdGaussian (Space D)) :=
  (integral_masked S _ _ (score_continuous ν D b u γ).measurable).symm

theorem meanScore_local (S : Finset ↥D) : SpinLocal D (meanScore ν D b u γ S) := by
  intro σ τ h
  simp only [meanScore, signal_reads D b σ τ h]

theorem meanScore_add (v : Site → Point 2) (δ : Site → ℝ) (S : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b (u + v) (γ + δ) S σ =
      meanScore ν D b u γ S σ + meanScore ν D b v δ S σ := by
  simp only [meanScore, score_add]
  exact integral_add ((score_shift ν D b u γ _).integrable (by norm_num))
    ((score_shift ν D b v δ _).integrable (by norm_num))

theorem meanScore_smul (c : ℝ) (S : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b (c • u) (c • γ) S σ = c * meanScore ν D b u γ S σ := by
  simp only [meanScore, score_smul, integral_const_mul]

theorem meanScore_empty (σ : SpinConfiguration) :
    meanScore ν D b u γ ∅ σ = ∫ y, score ν D b u γ y ∂stdGaussian (Space D) := by
  have h : select ∅ (rawSignal D b σ) 0 = 0 := by ext; simp
  simp only [meanScore, h, add_zero]

theorem meanScore_full (σ : SpinConfiguration) :
    meanScore ν D b u γ Finset.univ σ =
      ∫ y, score ν D b u γ (y + rawSignal D b σ) ∂stdGaussian (Space D) := by
  have h : select Finset.univ (rawSignal D b σ) 0 = rawSignal D b σ := by ext; simp
  simp only [meanScore, h]

/-- Normalization of the true unmasked report gives zero mean. -/
theorem true_mean_zero :
    (∫ σ, meanScore ν D b u γ Finset.univ σ ∂ν.val.toMeasure) = 0 := by
  let F (s : Space D) := ∫ y, score ν D b u γ (y + s) ∂stdGaussian (Space D)
  have hi := integral_state ν D (fun ω => F (signal D b ω))
  simp only [signal_read] at hi
  simp only [meanScore_full]
  refine hi.trans ?_
  have hr := Local.integral_report (prior ν D) (signal D b)
    (prior_nonneg ν D) (prior_total ν D) (score ν D b u γ)
    (score_continuous ν D b u γ).measurable
    (fun _ => (score_shift ν D b u γ _).integrable (by norm_num))
  exact hr.symm.trans (Local.integral_score_zero _ _ _ (prior_nonneg ν D) (prior_total ν D))

end StressTensor.Affine
end
