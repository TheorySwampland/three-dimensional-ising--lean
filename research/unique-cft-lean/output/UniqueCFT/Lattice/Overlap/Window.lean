module

public import UniqueCFT.Lattice.Overlap.Scale

/-! Uniform smallness of the total observation weight times the local
spin variance and of all squared covariance rows in a small window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A weight bound in local susceptibility units suffices for both
estimates. The number of reports and the choice of sites are arbitrary. -/
theorem weighted_rows (ν : CriticalState) (L : ℝ) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ ∀ s d : ℝ, 1 ≤ s → 0 ≤ d →
      ∀ {ι : Type*} [Fintype ι] (x : ι → Site), Function.Injective x →
        (∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ L * s) →
        ∀ w : ι → ℝ, (∀ i, w i ≤ d / varianceScale ν s) →
        (∑ i, w i) * axialCorrelation ν ⌊s⌋₊ ≤ D * d ∧
        ∀ i, (∑ j, w j * spinCorrelation ν (x j - x i) ^ 2) ≤
          D * d * axialCorrelation ν ⌊s⌋₊ := by
  obtain ⟨D, hD, hb⟩ := window_bounds ν L hL
  refine ⟨D, hD, ?_⟩
  intro s d hs hd ι inst x hx hdiam w hw
  obtain ⟨hn, hr⟩ := hb s hs x hx hdiam
  have hs' := zero_lt_one.trans_le hs
  have hp := axial_pos ν s
  have hv := div_nonneg hd (varianceScale_pos ν hs').le
  constructor
  · calc
      _ ≤ (∑ _i : ι, d / varianceScale ν s) * axialCorrelation ν ⌊s⌋₊ :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hw i) hp.le
      _ ≤ D * s ^ 3 * (d / varianceScale ν s) * axialCorrelation ν ⌊s⌋₊ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hv) hp.le
      _ = D * d := by unfold varianceScale; field_simp
  · intro i
    calc
      _ ≤ ∑ j, d / varianceScale ν s * spinCorrelation ν (x j - x i) ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)
      _ ≤ d / varianceScale ν s * (D * s ^ 3 * axialCorrelation ν ⌊s⌋₊ ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hr i) hv
      _ = D * d * axialCorrelation ν ⌊s⌋₊ := by unfold varianceScale; field_simp

/-- A fixed nominal weight becomes arbitrarily small in the susceptibility
units of any sufficiently small relative window. -/
theorem small_relative_weight (ν : CriticalState) {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s ℓ : ℝ, 1 ≤ s → s ≤ θ * ℓ →
      C / varianceScale ν ℓ ≤ d / varianceScale ν s := by
  obtain ⟨γ, A, _, hγ, hA, hr⟩ := varianceScale_ratio ν
  let θ := min 1 (d / (C * A))
  have hθ : 0 < θ := lt_min zero_lt_one (by positivity)
  refine ⟨θ, hθ, fun s ℓ hs h => ?_⟩
  have hs' := zero_lt_one.trans_le hs
  have hℓ := pos_of_mul_pos_right (hs'.trans_le h) hθ.le
  have hsℓ := h.trans (mul_le_of_le_one_left hℓ.le (min_le_left _ _))
  have he : (s / ℓ) ^ (3 - 2 * γ) ≤ d / (C * A) := by
    calc
      _ ≤ (s / ℓ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge
        (div_pos hs' hℓ) ((div_le_one hℓ).mpr hsℓ) (by linarith)
      _ = s / ℓ := Real.rpow_one _
      _ ≤ θ := (div_le_iff₀ hℓ).mpr h
      _ ≤ _ := min_le_right _ _
  apply (div_le_div_iff₀ (varianceScale_pos ν hℓ) (varianceScale_pos ν hs')).mpr
  calc
    _ ≤ C * (A * (s / ℓ) ^ (3 - 2 * γ) * varianceScale ν ℓ) :=
      mul_le_mul_of_nonneg_left (hr s ℓ hs hsℓ) hC.le
    _ ≤ C * (A * (d / (C * A)) * varianceScale ν ℓ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hA.le) (varianceScale_pos ν hℓ).le) hC.le
    _ = _ := by field_simp

/-- Small-window bounds for pure noise and for a truncated box in the
presence of an outer report. The latter may have different total weight. -/
theorem small_window_rows (ν : CriticalState) (C L η : ℝ)
    (hC : 0 < C) (hL : 0 < L) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s ℓ : ℝ, 1 ≤ s → s ≤ θ * ℓ →
      ∀ {ι : Type*} [Fintype ι] (x : ι → Site), Function.Injective x →
        (∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ L * s) →
        ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        (∀ i, w i ≤ C / (ℓ ^ 3 * axialCorrelation ν ⌊ℓ⌋₊)) →
        (∑ i, w i) * axialCorrelation ν ⌊s⌋₊ ≤ η ∧
        ∀ i, (∑ j, w j * spinCorrelation ν (x j - x i) ^ 2) ≤
          η * axialCorrelation ν ⌊s⌋₊ := by
  obtain ⟨D, hD, hb⟩ := weighted_rows ν L hL
  obtain ⟨θ, hθ, h⟩ := small_relative_weight ν hC (div_pos hη hD)
  refine ⟨θ, hθ, ?_⟩
  intro s ℓ hs hℓ ι inst x hx hdiam w _ hw
  have hp := hb s _ hs (div_pos hη hD).le x hx hdiam w
    (fun i => (hw i).trans (h s ℓ hs hℓ))
  rwa [mul_div_cancel₀ _ hD.ne'] at hp

/-- The squared-correlation row multiplied by the full weight is uniformly
small. This is the form needed for the Gaussian rotation estimate. -/
theorem small_window (ν : CriticalState) (C L η : ℝ)
    (hC : 0 < C) (hL : 0 < L) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s ℓ : ℝ, 1 ≤ s → s ≤ θ * ℓ →
      ∀ {ι : Type*} [Fintype ι] (x : ι → Site), Function.Injective x →
        (∀ i j, (latticeRadius (x j - x i) : ℝ) ≤ L * s) →
        ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        (∀ i, w i ≤ C / (ℓ ^ 3 * axialCorrelation ν ⌊ℓ⌋₊)) →
        (∑ i, w i) * axialCorrelation ν ⌊s⌋₊ ≤ η ∧
        ∀ i, (∑ k, w k) * (∑ j, w j * spinCorrelation ν (x j - x i) ^ 2) ≤ η := by
  obtain ⟨θ, hθ, h⟩ := small_window_rows ν C L (min η 1) hC hL (lt_min hη zero_lt_one)
  refine ⟨θ, hθ, ?_⟩
  intro s ℓ hs hℓ ι inst x hx hdiam w hw hu
  obtain ⟨ht, hr⟩ := h s ℓ hs hℓ x hx hdiam w hw hu
  have hh := ht.trans (min_le_left _ _)
  refine ⟨hh, fun i => ?_⟩
  have hrow := (hr i).trans (mul_le_of_le_one_left (axial_pos ν s).le (min_le_right _ _))
  exact (mul_le_mul_of_nonneg_left hrow (Finset.sum_nonneg fun k _ => hw k)).trans hh

end UniqueCFT.Overlap
end
