module

public import StressTensor.Mirror.Component

/-! The two L² estimates needed on the physical spin system suffice for
the uniform PredictionBound used in the magnetic contact calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing
open StressTensor.Contact

variable {ν : CriticalState}

theorem prediction_record (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (s : ℕ) :
    SpinLocal (record s) (templatePrediction ν ℓ A s) := by
  by_cases h : s ≤ 1
  · rw [record, templatePrediction, ite_eq_left h, ite_eq_left h]
    exact (template_cubic ℓ).local_contract A
  rw [record, templatePrediction, ite_eq_right h, ite_eq_right h]
  exact recordPrediction_local _ _ _ _

theorem prediction_rms (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (s : ℕ) :
    (∫ σ, contract (latticeTensor ℓ σ 0) A * templatePrediction ν ℓ A s σ ∂ν.val.toMeasure) =
      rms ν (templatePrediction ν ℓ A s) ^ 2 := by
  rw [rms_sq]
  simp only [sq]
  by_cases h : s ≤ 1
  · rw [templatePrediction, ite_eq_left h]
  have ht := prediction_record ν ℓ A s
  rw [record, ite_eq_right h] at ht
  simpa only [templatePrediction, ite_eq_right h] using
    (recordPrediction_pair ν.val ((template_cubic ℓ).local_contract A) ht).symm

/-- Duality closes the bound without requiring strict positivity of any
pattern probability or excluding a vanishing component. -/
theorem prediction_from_cost (ℓ : ℝ × ℝ) (A : Tensor) (s : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (h : Cost ν (fun σ => contract (latticeTensor ℓ σ 0) A) D) :
    rms ν (templatePrediction ν ℓ A s) ≤ D / (max 1 (s : ℝ)) ^ 3 := by
  have hb := h.upper s _ (prediction_record ν ℓ A s)
  rw [prediction_rms, abs_of_nonneg (sq_nonneg _)] at hb
  have hn : 0 ≤ rms ν (templatePrediction ν ℓ A s) := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact hb.trans_eq (by ring)

/-- Each of the two uncalibrated observables only needs one orientation.
Permutation symmetry, zero trace and linearity give the full matrix bound. -/
theorem prediction_of_channels (ℓ : ℝ × ℝ) (hd : CubicDecay ν diagonal)
    (hf : CubicDecay ν face) : PredictionBound ν ℓ := by
  choose c hp hc using entry_decay ℓ hd hf
  let K := ∑ i, ∑ j, c i j
  have hk : 0 < K := Finset.sum_pos
    (fun i _ => Finset.sum_pos (fun j _ => hp i j) Finset.univ_nonempty) Finset.univ_nonempty
  refine ⟨K ^ 2, pow_pos hk _, ?_⟩
  intro s M hM A ha
  have h : Cost ν (fun σ => contract (latticeTensor ℓ σ 0) A) (M * K) := by
    have e : (fun σ => contract (latticeTensor ℓ σ 0) A) =
        fun σ => ∑ i, ∑ j, A i j * latticeTensor ℓ σ 0 i j := by
      funext σ
      rw [contract_comm]
      rfl
    rw [e]
    simp only [K, Finset.mul_sum]
    exact Cost.sum fun i => Cost.sum fun j => (hc i j).smul_le (hp _ _).le (ha _ _)
  rw [← rms_sq]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ rms ν (templatePrediction ν ℓ A s))
    (prediction_from_cost ℓ A s (mul_nonneg hM hk.le) h) 2).trans_eq ?_
  ring

/-- The same formulation with large real radii and the actual shell
operator. The shell radius is floor(t)+1. -/
theorem prediction_of_forecasts (ℓ : ℝ × ℝ) {D F : ℝ}
    (hd : ∀ᶠ t : ℝ in atTop, t ^ 3 *
      ‖Q ν t (reading ν ((bond_local 0).sub (bond_local 1)))‖ ≤ D)
    (hf : ∀ᶠ t : ℝ in atTop, t ^ 3 *
      ‖Q ν t (reading ν (average_local 0 1 (by decide)))‖ ≤ F) :
    PredictionBound ν ℓ :=
  prediction_of_channels ℓ (cubic_decay_of_Q _ hd) (cubic_decay_of_Q _ hf)

end StressTensor.Mirror
end
