module

public import NonGaussianQFT.Fourier.Diagonal
import NonGaussianQFT.Fourier.Damping
import NonGaussianQFT.Fourier.Parseval
import NonGaussianQFT.Fourier.Radius
import NonGaussianQFT.Sliding.Actual
import NonzeroQFT.SelectionBound

/-! The single-scale variational energy bound. The exponential damping is
removed after testing the spectral inequality against two finite profiles. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open Filter
open scoped Topology

namespace Fourier

/-- The sliding-scale estimate transports the diagonal lower bound to
every frequency at the prescribed radius. The constant is uniform in
the damping throughout the range `ρ^r ≥ 1/2`. -/
theorem exists_spectrum_bound (ν : CriticalState) (hIR : SelectionSlidingInfrared ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → (1/2 : ℝ) ≤ ρ^r →
      ∀ θ : Fin 3 → ℝ, boxSusceptibility ν r ≤
        C * (1 + (r : ℝ)^2 * ∑ i, dispersion (θ i)) * spectrum (damped ν ρ) θ := by
  obtain ⟨D, hD, hdiag⟩ := exists_diagonal_bound ν hIR
  obtain ⟨K, hK, hslide⟩ := hIR
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  intro r hr ρ hp hl hclose θ
  obtain ⟨k, hk, hkr, t, ht, hθ, hscale⟩ := exists_dispersion_radius θ r hr
  have hρk := hclose.trans (pow_le_pow_of_le_one hp.le hl.le hkr)
  have hχ : 0 < boxSusceptibility ν k := boxSusceptibility_pos_of_nonneg ν.spinCorrelation_nonneg k
  have hd : boxSusceptibility ν k ≤ D * spectrum (damped ν ρ) θ :=
    (hdiag k hk ρ hp hl hρk t ht).trans (mul_le_mul_of_nonneg_left
      ((spectrumComparison_damped ν hp hl).diagonal_le hθ) hD.le)
  let M := 1 + (r : ℝ)^2 * ∑ i, dispersion (θ i)
  have hM : 0 ≤ M := add_nonneg zero_le_one
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => dispersion_nonneg _))
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  calc
    boxSusceptibility ν r ≤ K * (boxSusceptibility ν k / (k : ℝ)^2) * (r : ℝ)^2 :=
      (div_le_iff₀ (by positivity)).mp (hslide r k hk hkr)
    _ ≤ K * (boxSusceptibility ν k / (k : ℝ)^2) * ((k : ℝ)^2 * M) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = K * M * boxSusceptibility ν k := by field_simp
    _ ≤ K * M * (D * spectrum (damped ν ρ) θ) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = K * D * M * spectrum (damped ν ρ) θ := by ring

/-- Damping disappears termwise in every finitely supported pairing. -/
theorem tendsto_form_damped (ν : CriticalState) (u v : Profile) :
    Tendsto (fun ρ => form (damped ν ρ) u v) (𝓝[<] 1) (𝓝 (cov ν u v)) := by
  have hρ : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [cov_eq]
  unfold form
  refine tendsto_finsetSum u.support fun x _ => tendsto_finsetSum v.support fun y _ => ?_
  simpa only [damped, one_pow, one_mul] using
    ((hρ.pow (∑ i, ((y - x) i).natAbs)).mul_const (spinCorrelation ν (y - x))).const_mul
      (u x * v y)

end Fourier

open Lattice.Fourier

/-- A sliding infrared bound implies the single-scale energy comparison with
the massive lattice Laplacian. No representation of the undamped covariance
as a summable kernel or an everywhere defined density is needed. -/
theorem hasEnergyBound_of_slidingInfrared (ν : CriticalState) (hIR : SelectionSlidingInfrared ν) :
    HasEnergyBound ν := by
  obtain ⟨C, hC, hs⟩ := exists_spectrum_bound ν hIR
  refine ⟨C, hC, fun r hr u v => ?_⟩
  have hρ : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hhalf : (1/2 : ℝ) < 1^r := by norm_num
  apply le_of_tendsto (tendsto_const_nhds.sub (tendsto_form_damped ν u u))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
    (hρ.pow r).eventually_const_lt hhalf] with ρ hp hclose
  exact energy_le_of_spectrum (summable_damped ν hp.1 hp.2) r hC
    (boxSusceptibility_pos_of_nonneg ν.spinCorrelation_nonneg r)
    (hs r hr ρ hp.1 hp.2 hclose.le) u v

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The actual critical free state satisfies the single-scale energy comparison. -/
theorem CriticalState.hasEnergyBound (ν : CriticalState) : Lattice.HasEnergyBound ν :=
  Lattice.hasEnergyBound_of_slidingInfrared ν ν.selectionSlidingInfrared

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
