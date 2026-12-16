module

public import UniqueCFT.Lattice.Wiring.Patch
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-!
# Axial normalization of wiring estimates

The square root of the susceptibility density and the square root of the
axial correlation are comparable on all lattice radii, with both costs
set to one for singletons.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI
open IsingI.BoxHit (density)

theorem sqrt_axial_pos (ν : CriticalState) (r : ℕ) :
    0 < Real.sqrt (axialCorrelation ν r) :=
  Real.sqrt_pos.mpr (ν.hasEnergyBound.axial_pos ν.selectionMMS _)

theorem sqrt_axial_le_patchScale (ν : CriticalState) (r : ℕ) :
    Real.sqrt (axialCorrelation ν r) ≤ Real.sqrt 27 * patchScale ν r := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp only [axialCorrelation, Nat.cast_zero, Pi.single_zero, spinCorrelation_zero,
      Real.sqrt_one, patchScale_zero, mul_one]
    exact Real.one_le_sqrt.mpr (by norm_num)
  rw [patchScale_of_pos ν hr, ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact ν.selectionMMS.axial_cube_le r hr

theorem exists_patchScale_le_sqrt_axial (ν : CriticalState) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r, patchScale ν r ≤ K * Real.sqrt (axialCorrelation ν r) := by
  obtain ⟨A, hA, hax⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨max 1 (Real.sqrt A), le_max_left _ _, ?_⟩
  intro r
  rcases r.eq_zero_or_pos with rfl | hr
  · simp only [axialCorrelation, Nat.cast_zero, Pi.single_zero, spinCorrelation_zero,
      Real.sqrt_one, patchScale_zero, mul_one]
    exact le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  rw [patchScale_of_pos ν hr, ← Real.sqrt_mul hA.le]
  apply Real.sqrt_le_sqrt
  rw [density, div_le_iff₀ (by positivity), mul_right_comm]
  exact hax _ hr

/-- Convert a ratio of the susceptibility densities to the axial convention. -/
theorem exists_ratio_le_axial (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ r R : ℕ, 0 < r → 0 < R →
      Real.sqrt (density ν R / density ν r) ≤
        K * (Real.sqrt (axialCorrelation ν R) / Real.sqrt (axialCorrelation ν r)) := by
  obtain ⟨A, hA, h⟩ := exists_patchScale_le_sqrt_axial ν
  refine ⟨A * Real.sqrt 27, by positivity, fun r R hr hR => ?_⟩
  rw [Real.sqrt_div (BoxHit.density_pos ν hR).le,
    ← patchScale_of_pos ν hr, ← patchScale_of_pos ν hR,
    ← mul_div_assoc, div_le_div_iff₀ (patchScale_pos ν r) (sqrt_axial_pos ν r)]
  calc
    _ ≤ A * Real.sqrt (axialCorrelation ν R) * (Real.sqrt 27 * patchScale ν r) :=
      mul_le_mul (h R) (sqrt_axial_le_patchScale ν r) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- Convert the two-endpoint prefactor. -/
theorem patch_factor_le_axial (ν : CriticalState) {C : ℝ} (hC : 0 ≤ C) (s t : ℕ) :
    C / (patchScale ν s * patchScale ν t) ≤
      27 * C / (Real.sqrt (axialCorrelation ν s) * Real.sqrt (axialCorrelation ν t)) := by
  rw [div_le_div_iff₀ (mul_pos (patchScale_pos ν s) (patchScale_pos ν t))
    (mul_pos (sqrt_axial_pos ν s) (sqrt_axial_pos ν t))]
  calc
    _ ≤ C * ((Real.sqrt 27 * patchScale ν s) * (Real.sqrt 27 * patchScale ν t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_axial_le_patchScale ν s)
        (sqrt_axial_le_patchScale ν t) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (patchScale_pos ν s).le)) hC
    _ = _ := by
      rw [mul_mul_mul_comm (Real.sqrt 27), ← sq, Real.sq_sqrt (by norm_num)]
      ring

/-- The two-patch estimate with the axial arm normalization, including
either or both singleton terminals. -/
theorem exists_patch_axial (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (T : Finset Site) (o p : Site) (s t : ℕ),
      (0 < s → translate o (box (b * s)) ⊆ T) →
      (0 < t → translate p (box (b * t)) ⊆ T) →
      b * s + b * t ≤ latticeRadius (p - o) →
      ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnBox o s h → OnBox p t k →
        wirePair (Harnack.coupling (graph T)) h k ≤
        C / (Real.sqrt (axialCorrelation ν s) * Real.sqrt (axialCorrelation ν t)) * G T o p := by
  obtain ⟨b, C, hb, hC, hw⟩ := exists_patch ν
  refine ⟨b, 27 * C, hb, by positivity, ?_⟩
  intro T o p s t ho hp hfar h k hh hk hx hy
  exact (hw T o p s t ho hp hfar h k hh hk hx hy).trans
    (mul_le_mul_of_nonneg_right (patch_factor_le_axial ν (zero_le_one.trans hC) s t)
      (G_nonneg T o p))

end UniqueCFT.Wiring
end
