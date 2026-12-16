module

public import UniqueCFT.Analysis.MultiplicativeSlope
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import NonzeroQFT.SelectionMMS
import NonzeroQFT.BalancedSusceptibility
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio
import UniqueCFT.Analysis.HarmonicProfile

/-! A logarithmic exponent measured on the coordinate axis gives the
same exponent in every lattice direction. The conclusion uses the
Euclidean distance in lattice units and the cofinite filter on sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation
  latticeRadius latticeRadius_cast mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (selectionMMS hasEnergyBound)

/-- Every bounded cube contains only finitely many lattice sites. -/
theorem tendsto_lattice_radius :
    Tendsto (fun x : Site => (latticeRadius x : ℝ)) cofinite atTop := by
  have hn : Tendsto (fun x : Site => latticeRadius x) cofinite atTop := by
    refine tendsto_atTop.mpr fun n => mem_cofinite.mpr ?_
    refine (box n).finite_toSet.subset fun x hx => ?_
    exact mem_box_iff_latticeRadius_le.mpr (not_le.mp hx).le
  exact tendsto_natCast_atTop_atTop.comp hn

/-- Comparison between the lattice supremum radius and Euclidean distance. -/
theorem lattice_radius_bounds (x : Site) :
    (latticeRadius x : ℝ) ≤ radius (latticePoint 1 x) ∧
    radius (latticePoint 1 x) ≤ 3 * (latticeRadius x : ℝ) := by
  rw [latticeRadius_cast]
  let v := latticePoint 1 x
  refine ⟨norm_le_euclidean_radius v, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => v i ^ 2) (‖v‖ ^ 2) (by
    intro i _
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg v), ← Real.norm_eq_abs]
    exact norm_le_pi_norm v i)
  refine h.trans ?_
  change Finset.univ.card (α := Fin 3) • ‖v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith only [sq_nonneg ‖v‖]

/-- Escape from all finite sets of sites forces Euclidean distance to infinity. -/
theorem tendsto_euclidean_radius :
    Tendsto (fun x : Site => radius (latticePoint 1 x)) cofinite atTop :=
  tendsto_atTop_mono (fun x => (lattice_radius_bounds x).1) tendsto_lattice_radius

/-- Two fixed changes of Euclidean radius suffice in the MMS comparison. -/
theorem spin_between_axial (ν : CriticalState) (x : Site) :
    axialCorrelation ν ⌊3 * radius (latticePoint 1 x)⌋₊ ≤ spinCorrelation ν x ∧
    spinCorrelation ν x ≤ axialCorrelation ν ⌊(1 / 3) * radius (latticePoint 1 x)⌋₊ := by
  have hm := selectionMMS ν
  obtain ⟨hl, hu⟩ := lattice_radius_bounds x
  refine ⟨(hm.antitone ?_).trans (hm.lower x), (hm.upper x).trans (hm.antitone ?_)⟩
  · have h := Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).natAbs)
      (latticeRadius x) (fun i hi => Finset.le_sup (f := fun j => (x j).natAbs) hi)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine h.trans (Nat.le_floor ?_)
    push_cast
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  · exact Nat.floor_le_of_le (by linarith only [hu])

/-- An axial logarithmic exponent is the global lattice exponent, even
when the directions of the displacements do not converge. -/
theorem log_spin_of_log_axial (ν : CriticalState) {b : ℝ}
    (h : Tendsto (fun r : ℝ => Real.log (axialCorrelation ν ⌊r⌋₊) / Real.log r)
      atTop (𝓝 b)) :
    Tendsto (fun x : Site => Real.log (spinCorrelation ν x) /
      Real.log (radius (latticePoint 1 x))) cofinite (𝓝 b) := by
  have hl := (tendsto_log_slope_mul h (by norm_num : (0 : ℝ) < 3)).comp tendsto_euclidean_radius
  have hu := (tendsto_log_slope_mul h (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_euclidean_radius
  have hp (k : ℕ) : 0 < axialCorrelation ν k :=
    (hasEnergyBound ν).axial_pos (selectionMMS ν) k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [tendsto_euclidean_radius.eventually (eventually_gt_atTop 1)] with x hx
    exact div_le_div_of_nonneg_right (Real.log_le_log (hp _) (spin_between_axial ν x).1)
      (Real.log_pos hx).le
  · filter_upwards [tendsto_euclidean_radius.eventually (eventually_gt_atTop 1)] with x hx
    obtain ⟨h₁, h₂⟩ := spin_between_axial ν x
    exact div_le_div_of_nonneg_right (Real.log_le_log ((hp _).trans_le h₁) h₂)
      (Real.log_pos hx).le

/-- A single lattice dilation ratio for a comparison unit determines
the logarithmic slope of the original axial spin covariance. -/
theorem log_axial_of_comparison (ν : CriticalState) {z : ℝ → ℝ} {Δ C : ℝ}
    (hC : 0 < C) (hc : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < z a ∧
      axialCorrelation ν ⌊1 / a⌋₊ ≤ C * z a ^ 2 ∧
      z a ^ 2 ≤ C * axialCorrelation ν ⌊1 / a⌋₊)
    (hz : Tendsto (fun a => z (Real.exp (-1) * a) / z a) (𝓝[>] 0)
      (𝓝 (Real.exp (-1) ^ Δ))) :
    Tendsto (fun r : ℝ => Real.log (axialCorrelation ν ⌊r⌋₊) / Real.log r)
      atTop (𝓝 (-2 * Δ)) := by
  have hm := selectionMMS ν
  exact tendsto_log_slope_of_comparison (q := fun r => axialCorrelation ν ⌊r⌋₊)
    (fun _ => (hasEnergyBound ν).axial_pos hm _)
    (fun _ _ h => hm.antitone (Nat.floor_mono h)) hC hc hz

end UniqueCFT.TwoPoint
end
