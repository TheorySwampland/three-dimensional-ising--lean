module

public import UniqueCFT.Analysis.DyadicDecay
public import UniqueCFT.Lattice.BubblePower
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio

/-! The remaining input for the two strict sliding powers is a single
strict contraction at ratio two on the tail. The contraction can be tested
on any comparable observable, for example a pair of separated windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Two-sided strict sliding powers for the axial two-point function
at radii rounded down to the lattice. -/
def AxialSlidingPower (ν : CriticalState) : Prop :=
  ∃ p m A : ℝ, 1 < p ∧ p < m ∧ m < 3/2 ∧ 0 < A ∧
    ∀ r R : ℝ, 1 ≤ r → r ≤ R →
      A⁻¹ * (r / R) ^ m ≤ axialCorrelation ν ⌊R⌋₊ / axialCorrelation ν ⌊r⌋₊ ∧
      axialCorrelation ν ⌊R⌋₊ / axialCorrelation ν ⌊r⌋₊ ≤ A * (r / R) ^ p

/-- Strict sliding powers in the field normalization of Ising II. -/
def RootSlidingPower (ν : CriticalState) : Prop :=
  ∃ α γ A : ℝ, 1/2 < α ∧ α < γ ∧ γ < 3/4 ∧ 0 < A ∧
    ∀ r R : ℝ, 1 ≤ r → r ≤ R →
      A⁻¹ * (r / R) ^ γ ≤
        Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊r⌋₊) ∧
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊r⌋₊) ≤
        A * (r / R) ^ α

/-- A contraction for an auxiliary observable comparable to the axial
function combines with the unconditional square-bubble estimate. -/
theorem axial_sliding_of_comparable (ν : CriticalState) {H : ℝ → ℝ} {c C θ : ℝ}
    (hc : 0 < c) (hθ : θ < 1)
    (h : ∀ᶠ x : ℝ in atTop, c * axialCorrelation ν ⌊x⌋₊ ≤ H x ∧
      H x ≤ C * axialCorrelation ν ⌊x⌋₊ ∧ 2 * H (2 * x) ≤ θ * H x) :
    AxialSlidingPower ν := by
  let q := fun x : ℝ => axialCorrelation ν ⌊x⌋₊
  have hpos (x) : 0 < q x := ν.hasEnergyBound.axial_pos ν.selectionMMS _
  have hmono : Antitone q := fun _ _ hxy => ν.axial_antitone (Nat.floor_mono hxy)
  obtain ⟨m, A, hm, hm', hA, hlow⟩ := axial_lower_power ν
  obtain ⟨p, B, hp, hpm, hB, hup⟩ := Dyadic.upper_power_of_contraction
    hmono (fun x _ => (hpos x).le) hc hθ hm h
  have hmax : 0 < max A B := hA.trans_le (le_max_left _ _)
  refine ⟨p, m, max A B, hp, hpm, hm', hmax, fun r R hr hR => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hR
  change (max A B)⁻¹ * (r / R) ^ m ≤ q R / q r ∧ q R / q r ≤ max A B * (r / R) ^ p
  constructor
  · rw [le_div_iff₀ (hpos r), mul_assoc, inv_mul_le_iff₀ hmax]
    exact (hlow r R hr hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos R).le)
  · rw [div_le_iff₀ (hpos r)]
    refine (hup r R hr hR).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hpos r).le

/-- The special case where the axial correlation itself contracts. -/
theorem axial_sliding_of_contraction (ν : CriticalState) {θ : ℝ} (hθ : θ < 1)
    (h : ∀ᶠ x : ℝ in atTop, 2 * axialCorrelation ν ⌊2 * x⌋₊ ≤ θ * axialCorrelation ν ⌊x⌋₊) :
    AxialSlidingPower ν := by
  apply axial_sliding_of_comparable ν (H := fun x => axialCorrelation ν ⌊x⌋₊) (C := 1)
    one_pos hθ
  simpa only [one_mul, le_refl, true_and] using h

private theorem sqrt_power {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    Real.sqrt (x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, mul_one_div]

/-- Taking the positive square root halves both exponents. -/
theorem AxialSlidingPower.root {ν : CriticalState} (h : AxialSlidingPower ν) :
    RootSlidingPower ν := by
  obtain ⟨p, m, A, hp, hpm, hm, hA, h⟩ := h
  refine ⟨p/2, m/2, Real.sqrt A, by linarith, by linarith, by linarith,
    Real.sqrt_pos.mpr hA, fun r R hr hR => ?_⟩
  have hr0 := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hR
  have hdiv : 0 ≤ r / R := by positivity
  have hq := ν.hasEnergyBound.axial_pos ν.selectionMMS ⌊R⌋₊
  obtain ⟨hlo, hhi⟩ := h r R hr hR
  have hl := Real.sqrt_le_sqrt hlo
  have hu := Real.sqrt_le_sqrt hhi
  rw [Real.sqrt_mul (inv_nonneg.mpr hA.le), Real.sqrt_inv, sqrt_power hdiv,
    Real.sqrt_div hq.le] at hl
  rw [Real.sqrt_mul hA.le, sqrt_power hdiv, Real.sqrt_div hq.le] at hu
  exact ⟨hl, hu⟩

end UniqueCFT.TwoPoint
end
