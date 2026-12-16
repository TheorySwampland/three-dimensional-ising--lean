module

public import UniqueCFT.Lattice.TwoPoint.Slope
public import UniqueCFT.Model.Exponent
import UniqueCFT.Limit.Dilation

/-! Logarithmic spin asymptotics of the lattice. In particular the
anomalous exponent is strictly positive and unique whenever a variance
probe has a scaling exponent. The argument uses no pure-power amplitude. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)

variable {ν : CriticalState} {p q : NormalizationTest} {Δ δ : ℝ} {μ : FieldLaw}

/-- Only one fixed dilation ratio is needed to identify the logarithmic
slope of the original lattice covariance. -/
theorem axial_log_slope_of_one_ratio (ν : CriticalState) (p : NormalizationTest)
    (h : Tendsto (fun a => normalization ν p (Real.exp (-1) * a) / normalization ν p a)
      (𝓝[>] 0) (𝓝 (Real.exp (-1) ^ Δ))) :
    Tendsto (fun r : ℝ => Real.log (axialCorrelation ν ⌊r⌋₊) / Real.log r)
      atTop (𝓝 (-2 * Δ)) := by
  obtain ⟨_, hC, hc⟩ := eventually_axial_comparison_pos ν p
  exact TwoPoint.log_axial_of_comparison ν hC hc h

/-- The index of a variance probe fixes the axial spin exponent. -/
theorem axial_log_slope (hΔ : HasScalingExponent ν p Δ) :
    Tendsto (fun r : ℝ => Real.log (axialCorrelation ν ⌊r⌋₊) / Real.log r)
      atTop (𝓝 (-2 * Δ)) :=
  axial_log_slope_of_one_ratio ν p (hΔ _ (Real.exp_pos _))

/-- Two probes cannot produce different indices, even without convergence
in law or existence of a limit of their variance ratio. -/
theorem spin_exponent_unique (ν : CriticalState)
    (hΔ : HasScalingExponent ν p Δ) (hδ : HasScalingExponent ν q δ) : Δ = δ := by
  have h := tendsto_nhds_unique (axial_log_slope (ν := ν) hΔ) (axial_log_slope (ν := ν) hδ)
  linarith

/-- All lattice directions have the same logarithmic spin exponent. -/
theorem spin_log_slope (hΔ : HasScalingExponent ν p Δ) :
    Tendsto (fun x : Site => Real.log (spinCorrelation ν x) /
      Real.log (radius (latticePoint 1 x))) cofinite (𝓝 (-2 * Δ)) :=
  TwoPoint.log_spin_of_log_axial ν (axial_log_slope (ν := ν) hΔ)

/-- The exponent correction tends to zero outside finite subsets of the
lattice. No limit is asserted for the multiplicative prefactor. -/
theorem spin_power_asymptotic (hΔ : HasScalingExponent ν p Δ) :
    ∃ ε : Site → ℝ, Tendsto ε cofinite (𝓝 0) ∧
      ∀ᶠ x in cofinite, spinCorrelation ν x = radius (latticePoint 1 x) ^ (-2 * Δ + ε x) := by
  let b (x : Site) := Real.log (spinCorrelation ν x) / Real.log (radius (latticePoint 1 x))
  refine ⟨fun x => b x - -2 * Δ, ?_, ?_⟩
  · simpa only [sub_self] using (spin_log_slope (ν := ν) hΔ).sub_const (-2 * Δ)
  filter_upwards [TwoPoint.tendsto_euclidean_radius.eventually (eventually_gt_atTop 1)]
    with x hx
  have hp : 0 < spinCorrelation ν x := by
    have h := (TwoPoint.spin_between_axial ν x).1
    exact lt_of_lt_of_le
      ((ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.hasEnergyBound ν).axial_pos
        (ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.selectionMMS ν) _) h
  rw [add_sub_cancel, Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  unfold b
  rw [mul_div_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hp]

/-- The observed logarithmic slope, in the usual anomalous dimension
convention, is strictly between the free and square-bubble thresholds. -/
theorem anomalous_dimension (hΔ : HasScalingExponent ν p Δ) :
    let η := 2 * Δ - 1
    0 < η ∧ η < 1 / 2 ∧
    Tendsto (fun x : Site => Real.log (spinCorrelation ν x) /
      Real.log (radius (latticePoint 1 x))) cofinite (𝓝 (-1 - η)) := by
  obtain ⟨hl, hu⟩ := spin_exponent_bounds ν p Δ hΔ
  dsimp only
  rw [show -1 - (2 * Δ - 1) = -2 * Δ by ring]
  exact ⟨by linarith, by linarith, spin_log_slope (ν := ν) hΔ⟩

/-- A full limit produces the unique anomalous dimension of the original
spin system, expressed solely in terms of lattice correlations. -/
theorem unique_anomalous_dimension (hl : IsFullScalingLimit ν p μ) :
    ∃! η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      Tendsto (fun x : Site => Real.log (spinCorrelation ν x) /
        Real.log (radius (latticePoint 1 x))) cofinite (𝓝 (-1 - η)) := by
  obtain ⟨Δ, hΔ⟩ := exists_scaling_exponent (ν := ν) hl
  have h := anomalous_dimension (ν := ν) hΔ
  refine ⟨2 * Δ - 1, h, fun η hη => ?_⟩
  have e := tendsto_nhds_unique hη.2.2 h.2.2
  linarith

end UniqueCFT
end
