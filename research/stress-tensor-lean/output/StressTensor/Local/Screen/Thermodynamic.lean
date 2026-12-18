module

public import StressTensor.Local.Screen.Finite

/-! The free-box limit of each unnormalized likelihood observable.
The observed set is finite but may contain holes of any shape. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter MeasureTheory UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap
open IsingI.Harnack (coupling)
open scoped Topology

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

theorem likelihood_local (y : Affine.Space D) : SpinLocal D (likelihood D b y) :=
  fun σ τ h => congrArg (fun s => Gaussian.kernel s y) (Affine.signal_reads D b σ τ h)

theorem integral_likelihood (y : Affine.Space D) :
    (∫ σ, likelihood D b y σ ∂ν.val.toMeasure) =
      Mixture.density (Affine.prior ν D) (Affine.signal D b) y := by
  simpa only [Affine.signal_read, likelihood, Mixture.density] using!
    Affine.integral_state ν D (fun ω => Gaussian.kernel (Affine.signal D b ω) y)

private theorem sum_prior_mul {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    ∑ ω, Gibbs.prior J 0 ω * F ω = DSS.average J 0 F := by
  rw [DSS.average, Finset.sum_div]
  refine Finset.sum_congr ?_ fun ω _ => ?_
  · congr! 1
  · exact div_mul_eq_mul_div _ _ _

theorem weighted_tendsto (y : Affine.Space D) {I : Finset Site}
    {F : SpinConfiguration → ℝ} (hF : SpinLocal I F) :
    Tendsto (fun n => weighted D b n y F) atTop
      (𝓝 (∫ σ, F σ * likelihood D b y σ ∂ν.val.toMeasure)) := by
  refine (tendsto_box_pair ν hF (likelihood_local D b y)).congr' ?_
  filter_upwards [eventually_subset_box D] with n hn
  rw [← sum_prior_mul, weighted, Mixture.density]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Pi.mul_apply, mul_assoc, input_eq D b n hn]
  rfl

theorem boxDensity_tendsto (y : Affine.Space D) :
    Tendsto (fun n => boxDensity D b n y) atTop
      (𝓝 (∫ σ, likelihood D b y σ ∂ν.val.toMeasure)) := by
  refine (tendsto_box_average ν (likelihood_local D b y)).congr' ?_
  filter_upwards [eventually_subset_box D] with n hn
  rw [← sum_prior_mul, boxDensity, Mixture.density]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [input_eq D b n hn]
  rfl

theorem tendsto_density (y : Affine.Space D) :
    Tendsto (fun n => boxDensity D b n y) atTop
      (𝓝 (Mixture.density (Affine.prior ν D) (Affine.signal D b) y)) :=
  integral_likelihood ν D b y ▸ boxDensity_tendsto ν D b y

end StressTensor.Local.Screen
end
