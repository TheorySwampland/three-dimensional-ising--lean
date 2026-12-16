module

public import UniqueCFT.Analysis.Dyadic
public import UniqueCFT.Lattice.Bubble
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio

/-! A strict sliding lower power for the axial two-point function at
all real radii. Cube estimates are transferred by rounding down. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Record (bubble bubble_nonneg)

/-- Rounding down a real radius at least one loses at most a factor of two. -/
theorem floor_radius {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ ⌊r⌋₊ ∧ r ≤ 2 * (⌊r⌋₊ : ℝ) ∧ (⌊r⌋₊ : ℝ) ≤ r := by
  have hr0 := zero_le_one.trans hr
  have hn : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have hn' : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hn
  exact ⟨hn, by linarith only [Nat.lt_floor_add_one r, hn'], Nat.floor_le hr0⟩

/-- The square bubble grows by a fixed factor at every doubling, also for
real radii, because rounding commutes with doubling up to a favorable error. -/
theorem bubble_doubling_real (ν : CriticalState) :
    ∃ L : ℝ, 1 < L ∧ ∀ r : ℝ, 1 ≤ r → L * bubble ν ⌊r⌋₊ ≤ bubble ν ⌊2 * r⌋₊ := by
  obtain ⟨L, hL, h⟩ := bubble_doubling ν
  refine ⟨L, hL, fun r hr => (h _ (floor_radius hr).1).trans (bubble_mono ν ?_)⟩
  apply Nat.le_floor
  push_cast
  exact mul_le_mul_of_nonneg_left (floor_radius hr).2.2 (by norm_num)

/-- The square bubble has the order of the volume times the squared axial
correlation, with constants independent of the real radius. -/
theorem bubble_axial_real (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ 3 * axialCorrelation ν ⌊r⌋₊ ^ 2 ≤ bubble ν ⌊r⌋₊ ∧
      bubble ν ⌊r⌋₊ ≤ C * r ^ 3 * axialCorrelation ν ⌊r⌋₊ ^ 2 := by
  obtain ⟨c, C, hc, hC, hb⟩ := (IsingI.uniformBubble ν).squareBubble_axial
  refine ⟨c/8, C, by positivity, hC, fun r hr => ?_⟩
  obtain ⟨hn, hl, hu⟩ := floor_radius hr
  have hr0 := zero_le_one.trans hr
  obtain ⟨hlo, hhi⟩ := hb _ hn
  refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ c / 8 * (2 * (⌊r⌋₊ : ℝ)) ^ 3 := by gcongr
      _ = _ := by ring
  · gcongr

/-- A real-radius power gain for the full square bubble. -/
theorem bubble_lower_power (ν : CriticalState) :
    ∃ δ L : ℝ, 0 < δ ∧ δ < 1 ∧ 1 < L ∧
      ∀ r R : ℝ, 1 ≤ r → r ≤ R → (R / r) ^ δ * bubble ν ⌊r⌋₊ ≤ L * bubble ν ⌊R⌋₊ := by
  obtain ⟨L, hL, h⟩ := bubble_doubling_real ν
  obtain ⟨δ, hδ, hδ', hgain⟩ := Dyadic.small_exponent hL zero_lt_one
  refine ⟨δ, L, hδ, hδ', hL, fun _ _ hr hR => ?_⟩
  exact Dyadic.power_growth (B := fun t => bubble ν ⌊t⌋₊)
    (fun _ _ h => bubble_mono ν (Nat.floor_mono h)) (fun _ _ => bubble_nonneg ν _)
    h hδ.le hgain hr hR

/-- The critical axial correlation decays no faster than a power strictly
below 3/2, uniformly between arbitrary real radii at least one. -/
theorem axial_lower_power (ν : CriticalState) :
    ∃ p C : ℝ, 1 < p ∧ p < 3/2 ∧ 0 < C ∧
      ∀ r R : ℝ, 1 ≤ r → r ≤ R →
        (r / R) ^ p * axialCorrelation ν ⌊r⌋₊ ≤ C * axialCorrelation ν ⌊R⌋₊ := by
  obtain ⟨c, C, hc, hC, hbound⟩ := bubble_axial_real ν
  obtain ⟨L, hL, hd⟩ := bubble_doubling_real ν
  exact Dyadic.lower_power_of_cube (B := fun t => bubble ν ⌊t⌋₊)
    (q := fun t => axialCorrelation ν ⌊t⌋₊) hc hC
    (fun _ _ => ν.spinCorrelation_nonneg _)
    (fun _ _ h => bubble_mono ν (Nat.floor_mono h)) hbound hL hd

end UniqueCFT.TwoPoint
end
