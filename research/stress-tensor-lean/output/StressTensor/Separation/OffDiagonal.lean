module

public import StressTensor.Separation.AngularJet

/-! The two exact identities for any collision represented by one
polar pair of states on the conformal Ising sphere space. -/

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

theorem Polar.shifted_radial (h : Polar hμ hcf V H X Y) {m n : ℕ} (hm : n < m)
    (θ : ℝ) : radialCoefficient n
      (fun r => power (2*Δ) r * jet m (ray (shifted V r) θ)) =
    radialCoefficient n (fun r => (⟪component hcf.1 0 (innerJet m X θ),Y r⟫ : ℂ)) +
      ∑ q ∈ levels hμ hcf n, radialCoefficient n (fun r => power q r *
        (⟪component hcf.1 q (innerJet m X θ),Y r⟫ : ℂ)) := by
  have hy : ContinuousAt (fun r : ℝ => Y r) 0 := by
    have hc : ContinuousAt Y (((0 : ℝ) : ℂ)) := by simpa using (h.outer 0).continuousAt
    exact hc.comp Complex.continuous_ofReal.continuousAt
  rw [radial_congr (h.shifted_jet m θ), radial_add,
    outer_term hcf.1 (h.outer m) (X 1) hm θ, add_zero]
  exact spectral_coefficient hμ hcf n _ hy

theorem Polar.resolution (h : Polar hμ hcf V H X Y) :
    Resolution Δ (levels hμ hcf) V H := by
  refine ⟨h.diagonal, fun n => ⟨radialChannel hμ hcf X Y n, fun m hm => ?_⟩⟩
  rw [offDiagonalTerm, topJet_exchange _ (h.shifted_smooth m)]
  simp_rw [h.shifted_radial hm]
  rw [extract_add, h.vacuum_off, extract_sum _ _ (fun q θ => radialCoefficient n
    (fun r => power q r * (⟪component hcf.1 q (innerJet m X θ),Y r⟫ : ℂ)))]
  congr 1
  exact Finset.sum_congr rfl fun q hq => h.positive_off m n (levels_pos hμ hcf hq)

end StressTensor.Separation
end
