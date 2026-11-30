module

public import NonzeroQFT.SpectralPacketBernstein
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Bochner.Main
import Mathlib.Tactic.Linarith

/-! Bochner representation of transverse packet kernels. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit MeasureTheory
open scoped ComplexOrder NNReal

private theorem isPositiveDefinite_of_spatialQuadraticForm_nonneg
    {X : Type*} [AddCommGroup X] {F : X → ℂ}
    (hF : ∀ (ι : Type) [Fintype ι] (x : ι → X) (c : ι → ℂ),
      0 ≤ spatialQuadraticForm F x c) :
    IsPositiveDefinite F := by
  refine ⟨?_, fun m x c => (Complex.nonneg_iff.mp (hF (Fin m) x c)).1⟩
  intro x
  have h₀ : (F 0).im = 0 := by
    simpa [spatialQuadraticForm] using
      (Complex.nonneg_iff.mp (hF (Fin 1) (fun _ => 0) (fun _ => 1))).2.symm
  have h₁ := (Complex.nonneg_iff.mp (hF (Fin 2) ![0, x] ![1, 1])).2
  have hI := (Complex.nonneg_iff.mp (hF (Fin 2) ![0, x] ![1, Complex.I])).2
  apply Complex.ext
  · simp only [spatialQuadraticForm, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, sub_zero, zero_sub, one_mul, mul_one,
      Complex.star_def, map_one, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_add, h₀, Complex.conj_re] at hI ⊢
    linarith
  · simp only [spatialQuadraticForm, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, sub_zero, zero_sub, star_one, one_mul, mul_one,
      Complex.add_im, h₀, Complex.conj_im] at h₁ ⊢
    linarith

/-- A continuous spatial kernel with nonnegative finite Gram forms is the
characteristic function of a finite measure. -/
theorem exists_finiteMeasure_packetBochner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {F : V → ℂ} (hF : Continuous F)
    (hGram : ∀ (ι : Type) [Fintype ι] (x : ι → V) (c : ι → ℂ),
      0 ≤ spatialQuadraticForm F x c) :
    ∃ ξ : FiniteMeasure V, ∀ y, charFun ξ.toMeasure y = F y := by
  have hPD := isPositiveDefinite_of_spatialQuadraticForm_nonneg hGram
  let a := (F 0).re
  have ha : 0 ≤ a := hPD.eval_zero_nonneg
  by_cases hzero : a = 0
  · refine ⟨0, fun y => ?_⟩
    have hy : ‖F y‖ ≤ 0 := (hPD.bounded_by_zero y).trans_eq hzero
    rw [FiniteMeasure.toMeasure_zero, charFun_zero_measure,
      norm_le_zero_iff.mp hy]
  let φ (y : V) := (a : ℂ)⁻¹ * F y
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzero
  have hF0 : F 0 = (a : ℂ) := Complex.ext rfl hPD.eval_zero_real
  have hφ : Continuous φ := continuous_const.mul hF
  have hφPD : IsPositiveDefinite φ := by
    refine ⟨fun y => ?_, fun m x c => ?_⟩
    · simp [φ, hPD.hermitian y]
    · have hsum :
          (∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * φ (x i - x j)) =
            (a : ℂ)⁻¹ * spatialQuadraticForm F x c := by
        simp only [φ, spatialQuadraticForm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      change 0 ≤ (∑ i : Fin m, ∑ j : Fin m, star (c i) * c j * φ (x i - x j)).re
      rw [hsum, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr ha) (hPD.nonneg m x c)
  have hφ0 : φ 0 = 1 := by
    change (a : ℂ)⁻¹ * F 0 = 1
    rw [hF0, inv_mul_cancel₀ haC]
  obtain ⟨μ, hμ, _⟩ := bochner_theorem φ hφ hφPD hφ0
  refine ⟨a.toNNReal • μ.toFiniteMeasure, fun y => ?_⟩
  rw [FiniteMeasure.toMeasure_smul, charFun_apply, integral_smul_nnreal_measure]
  change (a.toNNReal : ℝ) • charFun (μ : Measure V) y = F y
  rw [Real.coe_toNNReal _ ha, hμ y, Complex.real_smul]
  change (a : ℂ) * ((a : ℂ)⁻¹ * F y) = F y
  rw [← mul_assoc, mul_inv_cancel₀ haC, one_mul]

end NonzeroQFT
end
