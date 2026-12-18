module

public import StressTensor.Separation.Polar

/-! At radial degree n the highest angular term of the diagonal
collision comes entirely from the vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hcf : IsConformalField μ Δ}
    {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {X Y : ℂ → Space μ}

theorem Polar.smooth (h : Polar hμ hcf V H X Y) (n : ℕ) :
    ContDiffAt ℝ n H 0 := by
  have hh := (readout (component hcf.1 0 (X 1))).contDiff.contDiffAt.comp 0 (h.outer n)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [h.vacuum] with v hv
  simpa only [Function.comp_apply, readout_left, power, norm_one, Real.one_rpow,
    Complex.ofReal_one, one_mul] using (hv 1 annulus_one).symm

theorem ray_limit (θ : ℝ) :
    Tendsto (fun r : ℝ => (r : ℂ) * wave 1 θ) (𝓝[>] 0) (𝓝 0) := by
  simpa using real_radius.mul_const (wave 1 θ)

theorem Polar.zero_diagonal (h : Polar hμ hcf V H X Y) (n : ℕ) (θ : ℝ) :
    radialCoefficient n (fun r =>
      (⟪component hcf.1 0 (X (wave 1 θ)), Y ((r : ℂ) * wave 1 θ)⟫ : ℂ)) =
      radialCoefficient n (ray H θ) := by
  apply radial_congr
  filter_upwards [(ray_limit θ).eventually h.vacuum] with r hr
  simpa only [ray, power, wave_norm, Real.one_rpow, Complex.ofReal_one, one_mul] using
    hr _ (annulus_wave θ)

theorem Polar.positive_diagonal (h : Polar hμ hcf V H X Y) (n : ℕ)
    {q : ℝ} (hq : 0 < q) :
    extract n (fun θ => radialCoefficient n (fun r => power q r *
      (⟪component hcf.1 q (X (wave 1 θ)), Y ((r : ℂ) * wave 1 θ)⟫ : ℂ))) = 0 := by
  simp_rw [h.circle_component hq, Finset.mul_sum]
  let f := fun k θ (r : ℝ) =>
    power q r * (wave k θ * channel hμ hcf X Y q k ((r : ℂ) * wave 1 θ))
  have he (θ : ℝ) := radial_sum n (band q) (fun k => f k θ)
  change extract n (fun θ => radialCoefficient n (fun r => ∑ k ∈ band q, f k θ r)) = 0
  simp_rw [he]
  rw [extract_sum _ _ (fun k θ => radialCoefficient n (f k θ))]
  exact Finset.sum_eq_zero fun k hk =>
    Separation.positive_diagonal hk (h.channel_smooth hq k n)

theorem Polar.diagonal (h : Polar hμ hcf V H X Y) (n : ℕ) :
    diagonalTerm Δ V n = topJet n H := by
  let F := fun θ (r : ℝ) => Y ((r : ℂ) * wave 1 θ)
  have ht (θ : ℝ) : ContinuousAt (F θ) 0 := by
    have h0 : ContinuousAt Y (((0 : ℝ) : ℂ) * wave 1 θ) := by
      simpa using (h.outer 0).continuousAt
    exact h0.comp (f := fun r : ℝ => (r : ℂ) * wave 1 θ) (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have he (θ : ℝ) := (radial_congr (n := n) (h.circle θ)).trans
    (spectral_coefficient hμ hcf n (X (wave 1 θ)) (ht θ))
  unfold diagonalTerm
  simp_rw [he]
  rw [extract_add, topJet_radial (h.smooth n)]
  have hv : (fun θ => radialCoefficient n (fun r =>
      (⟪component hcf.1 0 (X (wave 1 θ)),F θ r⟫ : ℂ))) =
      (fun θ => radialCoefficient n (ray H θ)) := funext (h.zero_diagonal n)
  rw [hv, add_eq_left]
  rw [extract_sum _ _ (fun q θ => radialCoefficient n (fun r =>
    power q r * (⟪component hcf.1 q (X (wave 1 θ)),F θ r⟫ : ℂ)))]
  exact Finset.sum_eq_zero fun q hq => h.positive_diagonal n (levels_pos hμ hcf hq)

end StressTensor.Separation
end
