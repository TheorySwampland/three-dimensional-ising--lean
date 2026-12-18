module

public import StressTensor.Template
public import NonzeroQFT.SelectionInput
import NonzeroQFT.SelectionGibbs
import NonzeroQFT.SelectionSymmetry
import NonGaussianQFT.Mirror.MMS

/-! Centering is exact at each microscopic site. Coordinate permutations
identify the three axial bonds. Two distinct face diagonals have the same
correlation by reflection of one coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (correlate spinCorrelation_abs spinCorrelation_swap)

variable (ν : CriticalState) (x : Site) (i j : Fin 3)

theorem spin_pair (x y : Site) :
    (∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure) = spinCorrelation ν (y - x) :=
  correlate ν x y

theorem integrable_pair (x y : Site) :
    Integrable (fun σ => spinValue σ x * spinValue σ y) ν.val.toMeasure :=
  ((continuous_spin x).mul (continuous_spin y)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem bond_mean :
    (∫ σ, bond σ x i ∂ν.val.toMeasure) = spinCorrelation ν (Pi.single 0 1) := by
  have he : spinCorrelation ν (-(Pi.single i 1 : Site)) =
      spinCorrelation ν (Pi.single i 1) := by
    rw [← spinCorrelation_abs ν (-(Pi.single i 1 : Site))]
    simpa only [Pi.neg_apply, abs_neg] using spinCorrelation_abs ν (Pi.single i 1)
  have hi : spinCorrelation ν (Pi.single i 1) = spinCorrelation ν (Pi.single 0 1) := by
    rw [← spinCorrelation_swap ν (Pi.single i 1) i]
    congr 1
    ext d
    simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
  unfold bond
  simp only [mul_add]
  rw [integral_div, integral_add (integrable_pair ν _ _) (integrable_pair ν _ _),
    spin_pair, spin_pair, add_sub_cancel_left, sub_right_comm x _ x, sub_self, zero_sub, he, hi]
  ring

theorem face_mean (h : i ≠ j) :
    (∫ σ, faceDifference σ x i j ∂ν.val.toMeasure) = 0 := by
  let u : Site := Pi.single i 1
  let v : Site := Pi.single j 1
  have habs : (fun d => |(u + v) d|) = fun d => |(v - u) d| := by
    funext d
    by_cases hd : d = i
    · subst d
      simp [u, v, h]
    simp [u, v, hd]
  have he : spinCorrelation ν (u + v) = spinCorrelation ν (v - u) := by
    rw [← spinCorrelation_abs ν (u + v), habs]
    exact spinCorrelation_abs ν (v - u)
  unfold faceDifference
  rw [integral_sub (integrable_pair ν _ _) (integrable_pair ν _ _), spin_pair, spin_pair,
    add_assoc, add_sub_cancel_left, add_sub_add_left_eq_sub, he, sub_self]

theorem face_average_mean (h : i ≠ j) :
    (∫ σ, faceAverage σ x i j ∂ν.val.toMeasure) = 0 := by
  have hi (y : Site) : Integrable (fun σ => faceDifference σ y i j) ν.val.toMeasure :=
    (continuous_face y i j).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [faceAverage]
  rw [integral_div, integral_add, integral_add, integral_add]
  simp only [face_mean ν _ i j h, add_zero, zero_div]
  all_goals first | exact hi _ | exact (hi _).add (hi _) | exact ((hi _).add (hi _)).add (hi _)

theorem tensor_mean (ℓ : ℝ × ℝ) :
    (∫ σ, latticeTensor ℓ σ x i j ∂ν.val.toMeasure) = 0 := by
  by_cases h : i = j
  · subst j
    have hi (d : Fin 3) : Integrable (fun σ => bond σ x d) ν.val.toMeasure :=
      (continuous_bond x d).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [latticeTensor, Matrix.of_apply, ite_true]
    rw [integral_div, integral_neg, integral_sub (hi i)
      ((integrable_finsetSum _ (fun d _ => hi d)).div_const 3),
      integral_div, integral_finsetSum _ (fun d _ => hi d)]
    simp only [bond_mean, Fin.sum_univ_three]
    ring
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right h]
  rw [integral_div, integral_neg, face_average_mean ν x i j h, neg_zero, zero_div]

/-- The complete microscopic clause of the challenge, independent of
any limit, any regularity input and even the values of the calibrations. -/
theorem centered (ℓ : ℝ × ℝ) : IsCenteredTemplate ν ℓ :=
  fun y => ⟨fun d e => tensor_mean ν y d e ℓ, fun σ =>
    ⟨tensor_symmetric ℓ σ y, tensor_trace ℓ σ y, tensor_even ℓ σ y⟩⟩

end StressTensor
end
