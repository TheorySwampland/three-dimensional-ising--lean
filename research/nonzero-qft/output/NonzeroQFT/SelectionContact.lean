module

public import NonzeroQFT.Magnetization
public import NonzeroQFT.SelectionBlockSum
public import NonzeroQFT.SelectionContactBump
public import NonzeroQFT.SelectionContactSum
public import NonzeroQFT.SelectionVariance

/-! Bounds on the covariance mass of displacement boxes in the units of the fixed probe. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The susceptibility of every fixed physical box is uniformly bounded in field units.
A compact test equal to one on the enlarged box detects all its displacements. -/
theorem CriticalState.exists_susceptibility_le_normalization_sq (ν : CriticalState) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ((N : ℝ)⁻¹)^3 * boxSusceptibility ν (L * N) ≤
        C * (normalization ν selectionProbe (N : ℝ)⁻¹)^2 := by
  obtain ⟨f, hfc, hf, ht⟩ := exists_susceptibility_test L
  obtain ⟨q, _, hq⟩ := ν.exists_probeFieldLaw_secondMoment_seminorm
  refine ⟨(q f)^2 + 1, by positivity, ?_⟩
  intro N hN
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hm := isMagnetizationAtMesh ha
  have hZ := (ν.selectionProbe_variance N hN hm).1
  have hfield := (hq N hN hm f).2
  have he := probeFieldLaw_product_integral ν selectionProbe hm f f
  simp only [← pow_two] at he
  rw [he, ← div_eq_inv_mul] at hfield
  calc
    _ ≤ ∫ σ, (rawMagnetization (N : ℝ)⁻¹ σ f)^2 ∂ν.val.toMeasure :=
      ν.susceptibility_le_raw_secondMoment_of_test L hfc hf N hN hm (ht N hN)
    _ ≤ (q f)^2 * (normalization ν selectionProbe (N : ℝ)⁻¹)^2 :=
      (div_le_iff₀ (sq_pos_of_pos hZ)).mp hfield
    _ ≤ _ := by gcongr; linarith

/-- A bound on the susceptibility ratio controls the normalized covariance mass in
the displacement box, with a constant independent of both radii. -/
theorem CriticalState.exists_covariance_mass_bound_of_ratio_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ m : ℕ, ∀ u : ℝ,
      boxSusceptibility ν m / boxSusceptibility ν N ≤ u →
      ((N : ℝ)⁻¹)^3 * ((normalization ν selectionProbe (N : ℝ)⁻¹)^2)⁻¹ *
        boxSusceptibility ν m ≤ C * u := by
  obtain ⟨C, hC, hb⟩ := ν.exists_susceptibility_le_normalization_sq 1
  refine ⟨C, hC, ?_⟩
  intro N hN m u hu
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hZ := (ν.selectionProbe_variance N hN (isMagnetizationAtMesh (inv_pos.mpr hn))).1
  have hχpos (k : ℕ) : 0 < boxSusceptibility ν k := by
    apply lt_of_lt_of_le (show 0 < spinCorrelation ν 0 by simp)
    apply Finset.single_le_sum (fun x _ => ν.spinCorrelation_nonneg x)
    simp [box, Fintype.mem_piFinset]
  have hbound := (div_le_iff₀ (sq_pos_of_pos hZ)).mpr (by simpa only [one_mul] using hb N hN)
  calc
    _ = (((N : ℝ)⁻¹)^3 * boxSusceptibility ν N /
        (normalization ν selectionProbe (N : ℝ)⁻¹)^2) *
        (boxSusceptibility ν m / boxSusceptibility ν N) := by
          field_simp [(hχpos N).ne', hZ.ne']
    _ ≤ _ := mul_le_mul hbound hu (div_nonneg (hχpos m).le (hχpos N).le) hC.le

/-- At a susceptibility record, the normalized mass in a displacement box with positive
radius is bounded by the physical radius of the box times a fixed constant. -/
theorem CriticalState.exists_record_covariance_mass_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ m : ℕ, 0 < m → m ≤ N →
      boxSusceptibility ν m / boxSusceptibility ν N ≤ (m : ℝ) / N →
      ((N : ℝ)⁻¹)^3 * ((normalization ν selectionProbe (N : ℝ)⁻¹)^2)⁻¹ *
        boxSusceptibility ν m ≤ C * ((m : ℝ) / N) := by
  obtain ⟨C, hC, hb⟩ := ν.exists_covariance_mass_bound_of_ratio_le
  refine ⟨C, hC, ?_⟩
  intro N hN m _ _ hrec
  exact hb N hN m ((m : ℝ) / N) hrec

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
