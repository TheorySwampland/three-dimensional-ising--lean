module

public import UniqueCFT.Lattice.TwoPoint.Power
public import UniqueCFT.Lattice.Wiring.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixing costs along a single scale-covariant tangent

The separation and the size of an observed block may be arbitrary sequences
of integer radii with positive physical limits. Axial ratios converge to
the exact power. A uniform comparison converts this into an upper bound
for the susceptibility-density ratios used in finite-volume mixing.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
  {K : CorrelationKernel} {Δ : ℝ} {r R : ℕ → ℕ} {r₀ R₀ : ℝ}

lemma eventually_radius_pos (hr : 0 < r₀)
    (h : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀)) :
    ∀ᶠ n in atTop, 0 < r n := by
  filter_upwards [h.eventually_const_lt hr] with n hn
  exact Nat.pos_of_ne_zero fun he => by simp [he] at hn

/-- The ratio for two moving integer radii, with no rounding convention. -/
theorem tendsto_axial_power (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hr : 0 < r₀) (hR : 0 < R₀)
    (tr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀))
    (tR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 R₀)) :
    Tendsto (fun n => axialCorrelation ν (R n) / axialCorrelation ν (r n))
      atTop (𝓝 ((r₀ / R₀) ^ (2 * Δ))) := by
  have h := TwoPoint.tendsto_axial_quotient hμ hK hR hr tR tr
  rw [TwoPoint.radial_power hμ hs hK hR, TwoPoint.radial_power hμ hs hK hr,
    mul_div_mul_right _ _ (TwoPoint.radial_pos hμ hK zero_lt_one).ne', neg_mul,
    Real.rpow_neg hR.le, Real.rpow_neg hr.le, inv_div_inv, ← Real.div_rpow hr.le hR.le] at h
  refine h.congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (hμ.1.1 n).ne', mul_div_cancel_left₀ _ (hμ.1.1 n).ne',
    Nat.floor_natCast, Nat.floor_natCast]

/-- A constant uniform in both integer radii. -/
theorem exists_density_ratio_axial (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → 0 < R →
      density ν R / density ν r ≤ C * (axialCorrelation ν R / axialCorrelation ν r) := by
  obtain ⟨A, hA, h⟩ := Wiring.exists_ratio_le_axial ν
  refine ⟨A ^ 2, sq_pos_of_pos hA, fun r R hr hR => ?_⟩
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h r R hr hR) 2
  have hpos (k : ℕ) : 0 < axialCorrelation ν k := Real.sqrt_pos.mp (Wiring.sqrt_axial_pos ν k)
  rwa [Real.sq_sqrt (div_nonneg (density_pos ν hR).le (density_pos ν hr).le), mul_pow,
    div_pow, Real.sq_sqrt (hpos R).le, Real.sq_sqrt (hpos r).le] at he

/-- The constant is fixed by the lattice state before the subsequence,
the tangent, and either moving radius are chosen. -/
theorem exists_density_ratio_power (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : NormalizationTest} {a : ℕ → ℝ}
      {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ},
      IsSubsequentialScalingLimit ν p a μ → IsScaleCovariant μ Δ →
      RepresentsSeparatedMoments μ K → ∀ {r R : ℕ → ℕ} {r₀ R₀ : ℝ},
      0 < r₀ → 0 < R₀ →
      Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀) →
      Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 R₀) →
      ∀ᶠ n in atTop, density ν (R n) / density ν (r n) ≤ C * (r₀ / R₀) ^ (2 * Δ) := by
  obtain ⟨A, hA, h⟩ := exists_density_ratio_axial ν
  refine ⟨A * 2, by positivity, ?_⟩
  intro p a μ K Δ hμ hs hK r R r₀ R₀ hr hR tr tR
  have hp := Real.rpow_pos_of_pos (div_pos hr hR) (2 * Δ)
  have ht := tendsto_axial_power hμ hs hK hr hR tr tR
  filter_upwards [eventually_radius_pos hr tr, eventually_radius_pos hR tR,
    ht.eventually_le_const (show (r₀ / R₀) ^ (2 * Δ) < 2 * (r₀ / R₀) ^ (2 * Δ) by
      linarith only [hp])] with n hnr hnR he
  rw [mul_assoc]
  exact (h _ _ hnr hnR).trans (mul_le_mul_of_nonneg_left he hA.le)

end UniqueCFT.Mixing

end
