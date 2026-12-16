module

public import IsingI.Magnetic.Thermodynamic
public import IsingI.PositiveCurrent

/-!
# Magnetic response with the square-bubble loss

For every positive integer reference scale the homogeneous magnetization
satisfies the two-power estimate (7). The same constants work for every
finite source profile in the unit interval, independently of its diameter.
Choosing the field inversely proportional to the bubble loss gives the
pointwise small-field estimate needed by the wall argument.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Record Filter

/-- The diagonal choice of the visit weights gives precisely the input
to the displacement cutoff. -/
theorem antiBubbleAt {D : Finset Site} (f : ↥D → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ℝ) (hh : 0 ≤ h) : AntiBubbleAt f h :=
  (Grid.graph D).fieldAntiBubble f f h hf hf hh

/-- The susceptibility amplitude is comparable with the square root of
the axial two-point function. Only the upper estimate is needed here. -/
theorem exists_amplitude_le (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ, 0 < R →
      amplitude ν R ≤ A * Real.sqrt (axialCorrelation ν R) := by
  obtain ⟨K, hK, h⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨Real.sqrt K, by positivity, fun R hR => ?_⟩
  rw [← Real.sqrt_mul hK.le]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity)]
  linarith only [h R hR]

/-- The response of an arbitrary finite source at every positive field.
There is no upper bound on the square-bubble loss in this statement. -/
theorem finite_response (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Finset Site} (f : ↥D → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → 0 < ∑ i, f i →
      ∀ R : ℕ, 0 < R → ∀ t : ℝ, 0 < t →
        mean f (t * baseField ν R) ≤ C * Real.sqrt (axialCorrelation ν R) *
          (loss ν R ^ ((3 : ℝ)⁻¹) * t ^ ((3 : ℝ)⁻¹) + t ^ ((5 : ℝ)⁻¹)) := by
  obtain ⟨K, hK, h⟩ := exists_alternative ν
  obtain ⟨A, hA, ha⟩ := exists_amplitude_le ν
  refine ⟨envelopeConstant K * A, mul_pos (envelopeConstant_pos hK) hA,
    fun {D} f hf hf' hS R hR t ht => ?_⟩
  have hw := loss_pos ν hR
  have hc := envelopeConstant_pos hK
  have he := envelope_bound hK hw.le ht (h f hf hf' hS
    (fun u hu => antiBubbleAt f hf u hu.le) R hR t ht)
  unfold normalized at he
  apply ((div_le_iff₀ (amplitude_pos ν hR)).mp he).trans
  calc
    _ ≤ envelopeConstant K *
        (loss ν R ^ ((3 : ℝ)⁻¹) * t ^ ((3 : ℝ)⁻¹) + t ^ ((5 : ℝ)⁻¹)) *
        (A * Real.sqrt (axialCorrelation ν R)) :=
      mul_le_mul_of_nonneg_left (ha R hR) (by positivity)
    _ = _ := by ring

/-- Equation (7) at the thermodynamic homogeneous field. -/
theorem homogeneous_response (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ t : ℝ, 0 < t →
      homogeneous (t * baseField ν R) ≤ C * Real.sqrt (axialCorrelation ν R) *
        (loss ν R ^ ((3 : ℝ)⁻¹) * t ^ ((3 : ℝ)⁻¹) + t ^ ((5 : ℝ)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := finite_response ν
  refine ⟨C, hC, fun R hR t ht => ?_⟩
  apply le_of_tendsto (tendsto_boxMean (mul_pos ht (baseField_pos ν hR)).le)
  refine Eventually.of_forall fun n =>
    h (D := box n) (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) ?_ R hR t ht
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    using box_card_pos n

/-- A single dimensionless choice of field makes every finite source
mean smaller than a prescribed fraction of the axial amplitude. -/
theorem finite_small_field (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ {D : Finset Site} (f : ↥D → ℝ),
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → 0 < ∑ i, f i →
        mean f (c * baseField ν R / loss ν R) ≤ ε * Real.sqrt (axialCorrelation ν R) := by
  obtain ⟨K, hK, h⟩ := exists_alternative ν
  obtain ⟨A, hA, ha⟩ := exists_amplitude_le ν
  obtain ⟨c, hc, hs⟩ := exists_small_parameter hK (div_pos hε hA)
  refine ⟨c, hc, fun R hR {D} f hf hf' hS => ?_⟩
  have ht := div_pos hc (loss_pos ν hR)
  have he := hs _ (loss_lower ν hR) _ (h f hf hf' hS
    (fun u hu => antiBubbleAt f hf u hu.le) R hR _ ht)
  unfold normalized at he
  rw [div_mul_eq_mul_div] at he
  apply ((div_le_iff₀ (amplitude_pos ν hR)).mp he).trans
  calc
    _ ≤ (ε / A) * (A * Real.sqrt (axialCorrelation ν R)) :=
      mul_le_mul_of_nonneg_left (ha R hR) (div_pos hε hA).le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']

/-- Small homogeneous field, uniformly in the scale. -/
theorem homogeneous_small_field (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R →
      homogeneous (c * baseField ν R / loss ν R) ≤ ε * Real.sqrt (axialCorrelation ν R) := by
  obtain ⟨c, hc, h⟩ := finite_small_field ν hε
  refine ⟨c, hc, fun R hR => ?_⟩
  have hp := div_pos (mul_pos hc (baseField_pos ν hR)) (loss_pos ν hR)
  apply le_of_tendsto (tendsto_boxMean hp.le)
  refine Eventually.of_forall fun n =>
    h R hR (D := box n) (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    using box_card_pos n

/-- Pointwise estimate for the uniform body field used with a pair of walls. -/
theorem small_field (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ (D : Finset Site) (x : ↥D),
      DSS.mean (Wall.J D) (fun _ => c * (Real.sqrt ((R : ℝ)^3 * boxSusceptibility ν R))⁻¹ /
        (bubble ν R / mass ν R)) x ≤ Real.sqrt (axialCorrelation ν R) / 4 := by
  obtain ⟨c, hc, h⟩ := homogeneous_small_field ν (ε := 1 / 4) (by norm_num)
  refine ⟨c, hc, fun R hR D x => ?_⟩
  have hp := div_pos (mul_pos hc (baseField_pos ν hR)) (loss_pos ν hR)
  exact (finite_le_homogeneous hp.le D x).trans ((h R hR).trans_eq (by ring))

end IsingI.Magnetic
end
