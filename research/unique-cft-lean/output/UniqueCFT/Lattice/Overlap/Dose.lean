module

public import UniqueCFT.Lattice.Overlap.Window
import UniqueCFT.Lattice.BubbleFinal

/-! Adding a second observation of the same site. The added signal in
a window of relative diameter u has squared dose proportional to
u^(2γ-3). The same exponent γ as in the sliding amplitude bound suffices
simultaneously for every sufficiently small relative window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {γ A : ℝ}

/-- Conversion of the added dose to the local susceptibility scale.
It uses only the lower sliding bound on the axial field unit. -/
theorem local_dose_scale (hA : 0 < A)
    (h : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A⁻¹ * (s / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊))
    {u R : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hs : 1 ≤ u * R) :
    u ^ (2 * γ - 3) * varianceScale ν (u * R) ≤ A ^ 2 * varianceScale ν R := by
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hr := h _ _ hs (mul_le_of_le_one_left hR.le hu')
  rw [mul_div_cancel_right₀ _ hR.ne', inv_mul_le_iff₀ hA, ← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.mpr (axial_pos ν _))] at hr
  have hh := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (axial_pos ν _).le, Real.sq_sqrt (axial_pos ν _).le,
    ← Real.rpow_mul_natCast hu.le, Nat.cast_ofNat, mul_comm γ] at hh
  calc
    _ = R ^ 3 * (u ^ (2 * γ) * axialCorrelation ν ⌊u * R⌋₊) := by
      unfold varianceScale
      rw [mul_pow, Real.rpow_sub hu, Real.rpow_ofNat]
      field_simp
    _ ≤ R ^ 3 * (A ^ 2 * axialCorrelation ν ⌊R⌋₊) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold varianceScale; ring

/-- The exterior report and the added report can occupy the same site.
Their independent noise directions add in squared norm. -/
def DoseBound (ν : CriticalState) (γ : ℝ) : Prop :=
  ∀ C η : ℝ, 0 < C → 0 < η → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ u R : ℝ, 0 < u → u ≤ ε → 1 ≤ u * R →
      ∀ w t : ℝ, w ≤ C * c * u ^ (2 * γ - 3) / varianceScale ν R →
        t ≤ C / varianceScale ν R → w + t ≤ η / varianceScale ν (u * R)

/-- The multiplier and threshold depend on the requested upper bound,
but not on the lattice resolution or the smallest positive window. -/
theorem dose_bound_of_sliding (hA : 0 < A)
    (h : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A⁻¹ * (s / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊)) :
    DoseBound ν γ := by
  intro C η hC hη
  obtain ⟨θ, hθ, hb⟩ := small_relative_weight ν hC (half_pos hη)
  let c := (η / 2) / (C * A ^ 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, min θ 1, hc, lt_min hθ zero_lt_one, min_le_right _ _, ?_⟩
  intro u R hu hu' hs w t hw ht
  have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hs) hu.le
  have hy := ht.trans (hb _ _ hs (mul_le_mul_of_nonneg_right (le_min_iff.mp hu').1 hR.le))
  have hx : w ≤ (η / 2) / varianceScale ν (u * R) := by
    apply hw.trans
    apply (div_le_div_iff₀ (varianceScale_pos ν hR) (varianceScale_pos ν (mul_pos hu hR))).mpr
    rw [mul_assoc (C * c)]
    apply (mul_le_mul_of_nonneg_left
      (local_dose_scale hA h hu (le_min_iff.mp hu').2 hs) (mul_pos hC hc).le).trans_eq
    unfold c
    field_simp
  exact (add_le_add hx hy).trans_eq (by rw [← add_div, add_halves])

/-- A single strict pair of exponents works for the axial comparisons
and for all simultaneous dose bounds. -/
theorem sliding_and_dose (ν : CriticalState) :
    ∃ α γ A : ℝ, 1 / 2 < α ∧ α < γ ∧ γ < 3 / 4 ∧ 0 < A ∧
      (∀ s R : ℝ, 1 ≤ s → s ≤ R →
        A⁻¹ * (s / R) ^ γ ≤
          Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊) ∧
        Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊) ≤
          A * (s / R) ^ α) ∧ DoseBound ν γ := by
  obtain ⟨α, γ, A, hα, hαγ, hγ, hA, hs⟩ := TwoPoint.root_sliding_power ν
  exact ⟨α, γ, A, hα, hαγ, hγ, hA, hs, dose_bound_of_sliding hA
    (fun s R h₁ h₂ => (hs s R h₁ h₂).1)⟩

end UniqueCFT.Overlap
end
