module

public import StressTensor.Affine.Score
public import UniqueCFT.Observation.Telescope

/-! Centered score increments, with the true and auxiliary noises
integrated out. Since we center after fixing each cell, the sum over
the whole partition is exactly the true conditional score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (Priority averageIncrement averageIncrement_apply
  averageIncrement_sub sum_averageIncrement cellIncrement)
open UniqueCFT.Mixing (SpinLocal)

variable {ι : Type*} [DecidableEq ι]
    (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (label : ↥D → ι)

def visible (A : Finset ι) : Finset ↥D := Finset.univ.filter fun i => label i ∈ A

theorem visible_full [Fintype ι] : visible D label Finset.univ = Finset.univ := by
  simp [visible]

theorem visible_empty : visible D label ∅ = ∅ := by simp [visible]

variable [Fintype ι]

/-- Integrated contrast increment at a labeled cell. -/
def uncentered (i : ι) : SpinConfiguration → ℝ :=
  averageIncrement (fun A => meanScore ν D b u γ (visible D label A)) i

/-- Centering takes the mean in the very same infinite-volume state. -/
def cell (i : ι) (σ : SpinConfiguration) : ℝ :=
  uncentered ν D b u γ label i σ - ∫ τ, uncentered ν D b u γ label i τ ∂ν.val.toMeasure

theorem uncentered_local (i : ι) : SpinLocal D (uncentered ν D b u γ label i) := by
  intro σ τ he
  unfold uncentered
  apply UniqueCFT.Observation.averageIncrement_congr
  intro A _
  simp only [cellIncrement, Pi.sub_apply, meanScore_local ν D b u γ _ σ τ he]

theorem cell_local (i : ι) : SpinLocal D (cell ν D b u γ label i) :=
  fun σ τ e => congrArg (· - _) (uncentered_local ν D b u γ label i σ τ e)

theorem cell_mean (i : ι) : (∫ σ, cell ν D b u γ label i σ ∂ν.val.toMeasure) = 0 := by
  unfold cell
  rw [integral_sub ((uncentered_local ν D b u γ label i).integrable ν.val)
    (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem uncentered_sum (σ : SpinConfiguration) :
    ∑ i, uncentered ν D b u γ label i σ =
      meanScore ν D b u γ Finset.univ σ - meanScore ν D b u γ ∅ σ := by
  rw [← Finset.sum_apply]
  unfold uncentered
  rw [sum_averageIncrement, visible_full, visible_empty]
  rfl

/-- Exact finite-volume telescoping, with no error from the first
pure-noise observation and no centering remainder. -/
theorem cell_sum (σ : SpinConfiguration) :
    ∑ i, cell ν D b u γ label i σ = meanScore ν D b u γ Finset.univ σ := by
  simp only [cell, Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ (fun i _ => (uncentered_local ν D b u γ label i).integrable ν.val)]
  simp only [uncentered_sum, meanScore_empty]
  rw [integral_sub ((meanScore_local ν D b u γ _).integrable ν.val)
    (integrable_const _), true_mean_zero, integral_const, probReal_univ, one_smul]
  ring

theorem uncentered_add (v : Site → Point 2) (δ : Site → ℝ) (i : ι) :
    uncentered ν D b (u + v) (γ + δ) label i =
      uncentered ν D b u γ label i + uncentered ν D b v δ label i := by
  funext σ
  simp only [uncentered, averageIncrement_apply, Fintype.expect_eq_sum_div_card,
    cellIncrement, Pi.sub_apply, Pi.add_apply, meanScore_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem uncentered_smul (c : ℝ) (i : ι) :
    uncentered ν D b (c • u) (c • γ) label i = c • uncentered ν D b u γ label i := by
  funext σ
  simp only [uncentered, averageIncrement_apply, Fintype.expect_eq_sum_div_card,
    cellIncrement, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, meanScore_smul, ← mul_sub,
    ← Finset.mul_sum, mul_div_assoc]

theorem cell_add (v : Site → Point 2) (δ : Site → ℝ) (i : ι) :
    cell ν D b (u + v) (γ + δ) label i = cell ν D b u γ label i + cell ν D b v δ label i := by
  funext σ
  simp only [cell, uncentered_add, Pi.add_apply]
  rw [integral_add ((uncentered_local ν D b u γ label i).integrable ν.val)
    ((uncentered_local ν D b v δ label i).integrable ν.val)]
  ring

theorem cell_smul (c : ℝ) (i : ι) :
    cell ν D b (c • u) (c • γ) label i = c • cell ν D b u γ label i := by
  funext σ
  simp only [cell, uncentered_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_sub]

/-- The only term lost by changing the origin is a constant translation
at the *same* signal strength and in the *same* finite cell. -/
theorem cell_recenter (A : Tensor) (z o : Site) (i : ι) :
    cell ν D b (velocity A o) γ label i = cell ν D b (velocity A z) γ label i +
      cell ν D b (fun _ => velocity A o z) 0 label i := by
  rw [← cell_add, add_zero]
  exact congrArg (fun v => cell ν D b v γ label i) (velocity_shift A z o)

end StressTensor.Affine
end
