module

public import NonGaussianQFT.Fourier.Box
public import NonGaussianQFT.Fourier.Comparison
import NonGaussianQFT.Fourier.Hankel
import NonGaussianQFT.Fourier.Parseval
import NonGaussianQFT.Fourier.Transverse

/-! The two reflection planes imply the coordinatewise comparison.
A high-pass cube then controls the damped spectral density from below at
the diagonal frequency corresponding to each lattice radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

/-- A tangential Fourier transform leaves a summable Hankel-positive
sequence in each normal direction. -/
theorem spectrumComparison_damped (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) :
    SpectrumComparison (spectrum (damped ν ρ)) := by
  intro θ i s t hst
  rw [spectrum_update ν hp hl θ i s, spectrum_update ν hp hl θ i t]
  exact hankel_spectrum_comparison _ (summable_slice (summable_damped ν hp hl) θ i)
    (slice_neg ν ρ θ i) (slice_hankel_family ν hp hl θ i) hst

/-- At common dispersion `4/k²` the spectral density dominates the box
susceptibility at radius `k`, uniformly in the damping whenever the damping
length is at least a constant times that radius. -/
theorem exists_diagonal_bound (ν : CriticalState) (hIR : SelectionSlidingInfrared ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 0 < k → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → (1/2 : ℝ) ≤ ρ^k →
      ∀ t : ℝ, (k : ℝ)^2 * dispersion t = 4 →
        boxSusceptibility ν k ≤ D * spectrum (damped ν ρ) (fun _ => t) := by
  obtain ⟨A, hA, c, hc, hcorner⟩ := exists_corner_bound ν hIR
  let C := (4 * (A : ℝ)^2)^3
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C * 125 / c, by positivity, ?_⟩
  intro k hk ρ hp hl hclose t ht
  have hcomp := spectrumComparison_damped ν hp hl
  have hlo := hcorner k hk ρ hp hl hclose
  rw [← form_corners_cube] at hlo
  have hhi := form_le_dot_of_spectrum (summable_damped ν hp hl)
    (corners (A*k) (cube (2*k))) (cube (2*k)) _ (hcomp.corners_le hA ht _)
  have hpos : 0 < c * (k : ℝ)^3 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  refine (hlo.trans hhi).trans ?_
  calc
    _ ≤ C * spectrum (damped ν ρ) (fun _ => t) * (125 * (k : ℝ)^3) :=
      mul_le_mul_of_nonneg_left (dot_cube_le hk) (mul_nonneg hC.le (hcomp.nonneg _))
    _ = _ := by field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
