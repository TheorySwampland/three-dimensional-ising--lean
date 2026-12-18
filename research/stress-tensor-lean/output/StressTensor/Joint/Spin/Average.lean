module

public import StressTensor.Joint.Spin.Average.Scale

/-! Exterior approximation of a single magnetic spin by a fixed smooth
window. The same window works for every mesh and every moving center,
and the error is uniform over all finite exterior readings at that mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer
open UniqueCFT.Report.Response (size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ ρ ε : ℝ}

/-- Uniform pairing approximation with every local reading beyond the
fixed physical margin. The window is chosen before the moving centers. -/
theorem magnetic_average_exterior (h : IsMagneticCFTLimit ν z μ W Δ) (x : Point 2)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧ (∀ y, 0 ≤ f y) ∧
      (∫ y, f y) = 1 ∧ tsupport (f : Point 2 → ℝ) ⊆ Metric.ball x (ρ / 2) ∧
      ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ u : ℕ → Site,
        Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x) →
        ∀ᶠ j in atTop, ∀ (S : Finset Site) (H : SpinConfiguration → ℝ),
          SpinLocal S H → (∀ y ∈ S, ⌊ρ / a j⌋₊ ≤ latticeRadius (y - u j)) →
          |∫ σ, (magnetic z (a j) (u j) σ - (z (a j) : ℝ) * rawMagnetization (a j) σ f) *
            H σ ∂ν.val.toMeasure| ≤ ε * ∫ σ, |H σ| ∂ν.val.toMeasure := by
  obtain ⟨b, K, C, ζ, _, _, _, hζ, hb⟩ := Average.estimate ν
  obtain ⟨δ, hδ, hδρ, hroom, herr⟩ := Average.choose_radius b C
    (Real.sqrt (ρ ^ (-2 * Δ))) hρ hζ hε
  let f : RealTest := unitBumpTest x (δ / 2) (half_pos hδ)
  have hf := isUnitBumpAt_unitBumpTest x (δ / 2) (half_pos hδ)
  refine ⟨f, hf.hasCompactSupport, hf.nonneg, hf.mass, ?_, ?_⟩
  · exact (closure_minimal hf.support Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith only [hδρ]))
  intro a ha u hu
  have he := Average.error_limit h ha hδ hρ hζ hf K C
  filter_upwards [Average.mesh_room ha hδ hρ hroom, Metric.tendsto_nhds.mp hu _ (half_pos hδ),
    he.eventually_lt_const herr] with j hj hprox hjε S H hH hS
  exact (hb z (ha.1 j) hj.1 hj.2 x f hf (u j) hprox S H hH hS).trans
    (mul_le_mul_of_nonneg_right hjε.le (size_nonneg ν H))

/-- The shell form for transferring a spin to a bulk-field realization. -/
theorem magnetic_average (h : IsMagneticCFTLimit ν z μ W Δ) (x : Point 2)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧ (∀ y, 0 ≤ f y) ∧
      (∫ y, f y) = 1 ∧ tsupport (f : Point 2 → ℝ) ⊆ Metric.ball x (ρ / 2) ∧
      ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ u : ℕ → Site,
        Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 x) →
        ∀ᶠ j in atTop, ∀ H : SpinConfiguration → ℝ,
          SpinLocal (shell (u j) (layer ρ (a j))) H →
          |∫ σ, (magnetic z (a j) (u j) σ - (z (a j) : ℝ) * rawMagnetization (a j) σ f) *
            H σ ∂ν.val.toMeasure| ≤ ε * ∫ σ, |H σ| ∂ν.val.toMeasure := by
  obtain ⟨f, hc, hf, hmass, hsupp, hp⟩ := magnetic_average_exterior h x hρ hε
  refine ⟨f, hc, hf, hmass, hsupp, ?_⟩
  intro a ha u hu
  filter_upwards [hp ha u hu] with j hj H hH
  exact hj _ H hH (fun y hy => (Nat.le_succ _).trans (mem_shell.mp hy).ge)

end StressTensor.Joint
end
