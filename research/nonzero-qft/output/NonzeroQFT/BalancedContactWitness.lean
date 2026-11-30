module

public import NonzeroQFT.SelectionBound
public import NonzeroQFT.SelectionVariance

/-! The positive reflected pairing at balanced susceptibility records. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory

/-- The box susceptibility of every critical state is strictly positive. -/
theorem CriticalState.boxSusceptibility_pos (ν : CriticalState) (N : ℕ) :
    0 < boxSusceptibility ν N :=
  boxSusceptibility_pos_of_nonneg ν.spinCorrelation_nonneg N

/-- A fixed compact positive-time probe has a uniform positive reflected second moment
when the half-box susceptibility is at most three quarters of the full-box susceptibility. -/
theorem exists_selection_pair_lower_bound_three_quarters (ν : CriticalState) :
    ∃ (f : RealTest) (ε : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < ε ∧
      ∀ N : ℕ, 16 ≤ N → IsMagnetizationAtMesh (N : ℝ)⁻¹ →
        boxSusceptibility ν (N / 2) / boxSusceptibility ν N ≤ 3 / 4 →
        ε ≤ ∫ ω : TemperedField, ω (reflectTest f) * ω f
          ∂(probeFieldLaw ν selectionProbe (N : ℝ)⁻¹).toMeasure := by
  obtain ⟨f, c, hfc, hft, hc, hraw⟩ :=
    exists_reflected_plateau_lower_bound_of_ratio ν ν.spinCorrelation_nonneg ν.correlate (3 / 4) (by norm_num)
  refine ⟨f, c / 27, hfc, hft, by positivity, ?_⟩
  intro N hN hm hratio
  obtain ⟨hz, hvar⟩ := ν.selectionProbe_variance N (by omega) hm
  rw [probeFieldLaw_product_integral ν _ hm, ← div_eq_inv_mul]
  apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
  calc
    _ ≤ (c / 27) * (27 * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = c * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N := by ring
    _ ≤ _ := hraw N hN hm hratio

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
