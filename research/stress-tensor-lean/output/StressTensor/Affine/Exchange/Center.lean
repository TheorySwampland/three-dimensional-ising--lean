module

public import StressTensor.Affine.Cell
public import StressTensor.Local.Evaluation

/-! Pointwise centering of the masked, noise-integrated directional score.
The speed is a free linear variable even after randomizing the order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open scoped NNRat

abbrev Speed := Site → Point 2
abbrev Reading := SpinConfiguration → ℝ
abbrev Operator := Speed →ₗ[ℝ] Reading

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

def centered (S : Finset ↥D) : Operator where
  toFun u σ := meanScore ν D b u 0 S σ - ∫ τ, meanScore ν D b u 0 S τ ∂ν.val.toMeasure
  map_add' u v := by
    funext σ
    have he (τ) := meanScore_add ν D b u 0 v 0 S τ
    simp only [add_zero] at he
    simp only [he, Pi.add_apply]
    rw [integral_add ((meanScore_local ν D b u 0 _).integrable ν.val)
      ((meanScore_local ν D b v 0 _).integrable ν.val)]
    ring
  map_smul' t u := by
    funext σ
    have he (τ) := meanScore_smul ν D b u 0 t S τ
    simp only [smul_zero] at he
    simp only [he, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, integral_const_mul, mul_sub]

theorem centered_apply (S : Finset ↥D) (u : Speed) (σ : SpinConfiguration) :
    centered ν D b S u σ = meanScore ν D b u 0 S σ -
      ∫ τ, meanScore ν D b u 0 S τ ∂ν.val.toMeasure := rfl

theorem centered_local (S : Finset ↥D) (u : Speed) : SpinLocal D (centered ν D b S u) :=
  fun σ τ e => congrArg (· - _) (meanScore_local ν D b u 0 S σ τ e)

@[simp] theorem centered_empty : centered ν D b ∅ = 0 := by
  ext u σ
  simp only [centered_apply, meanScore_empty, integral_const, probReal_univ,
    one_smul, sub_self, LinearMap.zero_apply, Pi.zero_apply]

theorem centered_full (u : Speed) : centered ν D b Finset.univ u =
    meanScore ν D b u 0 Finset.univ := by
  funext σ
  rw [centered_apply, true_mean_zero, sub_zero]

theorem centered_mean (S : Finset ↥D) (u : Speed) :
    (∫ σ, centered ν D b S u σ ∂ν.val.toMeasure) = 0 := by
  simp only [centered_apply]
  rw [integral_sub ((meanScore_local ν D b u 0 S).integrable ν.val) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem average_local (D : Finset Site) {L : Finset ι → Reading}
    (h : ∀ S, SpinLocal D (L S)) (i : ι) : SpinLocal D (averageIncrement L i) := by
  intro σ τ e
  refine averageIncrement_congr _ _ fun S _ => ?_
  simp only [cellIncrement, Pi.sub_apply, h _ σ τ e]

theorem average_center (D : Finset Site) {L : Finset ι → Reading}
    (h : ∀ A, SpinLocal D (L A)) (i : ι) (σ : SpinConfiguration) :
    averageIncrement (fun A σ => L A σ - ∫ τ, L A τ ∂ν.val.toMeasure) i σ =
      averageIncrement L i σ - ∫ τ, averageIncrement L i τ ∂ν.val.toMeasure := by
  have hi (π : Priority ι) : Integrable
      (fun τ => cellIncrement L i (π.predecessors i) τ) ν.val.toMeasure :=
    ((h _).integrable ν.val).sub ((h _).integrable ν.val)
  simp only [averageIncrement_apply, Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun π _ => hi π)]
  simp only [cellIncrement, Pi.sub_apply, integral_sub ((h _).integrable ν.val)
    ((h _).integrable ν.val), Finset.sum_sub_distrib]
  ring

/-- The increment of the centered score is the original cell, including its
centering under the same critical free state and its priority average. -/
theorem centered_increment (label : ↥D → ι) (i : ι) (u : Speed) :
    averageIncrement (fun A => centered ν D b (visible D label A)) i u =
      cell ν D b u 0 label i := by
  rw [Local.average_apply]
  funext σ
  exact average_center ν D (L := fun A => meanScore ν D b u 0 (visible D label A))
    (fun _ => meanScore_local ν D b u 0 _) i σ

end StressTensor.Affine.Exchange
end
