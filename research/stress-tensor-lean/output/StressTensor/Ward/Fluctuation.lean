module

public import StressTensor.Ward.Separation
public import StressTensor.Affine.Response

/-! Fixed-spin representation of a centered reveal increment. Here
centering is by the unconditional mean. The conditional mean is exactly
the corresponding spin cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Space)
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Observation (averageIncrement averageIncrement_apply cellIncrement)

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (label : ↥D → ι) (i : ι) (σ : SpinConfiguration)

def reveal (w : Noise D) : ℝ :=
  Affine.increment ν D b u γ label i (readPattern (Affine.stencil D) σ, w)

def fluctuation (w : Noise D) : ℝ :=
  reveal ν D b u γ label i σ w - ∫ τ, Affine.uncentered ν D b u γ label i τ ∂ν.val.toMeasure

theorem reveal_eq :
    reveal ν D b u γ label i σ =
      averageIncrement (fun A w => Affine.score ν D b u γ
        (Affine.report D b (Affine.visible D label A) σ w)) i := by
  funext w
  simp only [reveal, Affine.increment, Local.increment, averageIncrement_apply,
    cellIncrement, Pi.sub_apply, Affine.Y_report, Affine.score]

theorem reveal_memLp : MemLp (reveal ν D b u γ label i σ) 2 (noise D) := by
  rw [reveal_eq]
  apply UniqueCFT.Observation.memLp_averageIncrement
  intro A
  let S := Affine.visible D label A
  have h := (Affine.score_shift ν D b u γ (Affine.select S (Affine.rawSignal D b σ) 0)).comp_measurePreserving
    (Affine.select_preserving S)
  simpa only [noise, Affine.report, Affine.select_shift, Function.comp_def] using h

theorem fluctuation_memLp : MemLp (fluctuation ν D b u γ label i σ) 2 (noise D) :=
  (reveal_memLp ν D b u γ label i σ).sub (memLp_const _)

theorem fluctuation_measurable : Measurable (fluctuation ν D b u γ label i σ) := by
  have hm (S : Finset ↥D) : Measurable
      (fun w => Affine.score ν D b u γ (Affine.report D b S σ w)) := by
    simp only [Affine.report, Affine.select_shift]
    exact (Affine.score_continuous ν D b u γ).measurable.comp
      ((Affine.select_preserving S).measurable.add measurable_const)
  unfold fluctuation
  simp only [reveal_eq, averageIncrement_apply, Fintype.expect_eq_sum_div_card,
    cellIncrement, Pi.sub_apply]
  exact ((Finset.measurable_fun_sum _ fun _ _ => (hm _).sub (hm _)).div_const _).sub
    measurable_const

theorem fluctuation_mean :
    (∫ w, fluctuation ν D b u γ label i σ w ∂noise D) = Affine.cell ν D b u γ label i σ := by
  rw [show fluctuation ν D b u γ label i σ = fun w => reveal ν D b u γ label i σ w -
    ∫ τ, Affine.uncentered ν D b u γ label i τ ∂ν.val.toMeasure from rfl,
    integral_sub ((reveal_memLp ν D b u γ label i σ).integrable (by norm_num))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  exact congrArg (· - _) (Affine.increment_integral ν D b u γ label i σ)

theorem fluctuation_local (τ : SpinConfiguration) (h : ∀ x ∈ D, σ x = τ x) :
    fluctuation ν D b u γ label i σ = fluctuation ν D b u γ label i τ := by
  funext w
  simp only [fluctuation, reveal_eq, Affine.report, Affine.signal_reads D b σ τ h]

end StressTensor.Ward
end
