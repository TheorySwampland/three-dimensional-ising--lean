module

public import UniqueCFT.Conformal.ObservationBoundGridEstimates
public import UniqueCFT.Conformal.WardObservation

/-! Reduction to estimates on actual aligned spin observations. Both the
strict dimension bounds and uniform spatial mixing are derived from the
critical model. No separate continuum likelihood hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- Uniform control of aligned reports for a fixed test. Each finite
window can choose its own report space, local experiments and truncations.
The constants are fixed before the mesoscopic window is selected. -/
def AlignedEstimates (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (Δ : ℝ) (f : RealTest) : Prop :=
  ∀ b : ℝ, 2 ≤ b → ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
    ∃ B A P R ε : ℝ, 0 < ε ∧
      ∀ s : Scale, s.Calibrated Δ δ j → Window s.N s.M s.L s.h →
        R ≤ s.N → R ≤ s.M → R ≤ s.L → s.h < ε → s.M / s.N < ε →
        s.N * s.L * s.h < ε → s.M ^ 2 * s.L * s.h / s.N < ε →
        s.h * s.L ≤ 1/8 → b < s.L → 2 * b * s.ratio < 1 →
        ∀ G : AlignedGrid ν p μ Δ f s, 4 * G.M ≤ G.N →
          ∃ e : G.Report, Nonempty (e.Estimates B A P b)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {Δ : ℝ} {f : RealTest} {K : CorrelationKernel}

/-- The geometry, the common microscopic sequence and the spatial mixing
coefficient are chosen here, uniformly in the macroscopic scale window. -/
theorem AlignedEstimates.gridBound (he : AlignedEstimates ν p μ Δ f)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hf' : ∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) :
    GridBound Δ (fun N h => observationAttenuation Δ (testVariance f) N * cosineVariation Δ μ f h) := by
  obtain ⟨b, J, hb, hJ, hmix⟩ := exists_uniform_physicalMixing ν Δ
  have hb₀ : 0 < b := by linarith
  obtain ⟨R₀, ε₀, hε₀, hgrid⟩ := exists_alignedGrid (ν := ν) hμ Δ hf hf'
  intro δ hδ hδ' j hj
  obtain ⟨B, A, P, R, ε, hε, hcontrol⟩ := he b hb δ hδ hδ' j hj
  let η := min (min ε ε₀) (min ((2*b)⁻¹) (1/8))
  refine ⟨gridConstant B A P (2 * Δ) b J hb hJ, max (max R R₀) (b + 1),
    η, by unfold η; positivity, ?_⟩
  intro s hcal hw hN hM hL hh hmn hnl hml
  have hε₁ : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : η ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hlo : R ≤ max (max R R₀) (b + 1) := (le_max_left _ _).trans (le_max_left _ _)
  have hlarge : b < s.L :=
    (lt_add_one b).trans_le ((le_max_right _ _).trans hL)
  have hthin : 2 * b * s.ratio < 1 := by
    have hr : s.ratio < (2*b)⁻¹ :=
      hmn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * b)).trans_eq
      (mul_inv_cancel₀ (by positivity : (2 : ℝ) * b ≠ 0))
  have hsmall : s.h * s.L ≤ 1/8 := by
    have h := hnl.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_assoc] at h
    rw [mul_comm]
    exact (le_mul_of_one_le_left (mul_pos s.L_pos s.hh).le s.hN).trans h
  obtain ⟨G⟩ := hgrid s hw ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    (hh.trans_le hε₂) (hnl.trans_le hε₂)
  have hm : PhysicalMixing ν (fun n => (G.m n : ℝ)⁻¹) s.q b J := by
    rw [hcal.mix]
    exact hmix G.limit hs hK
  obtain ⟨e, ⟨d⟩⟩ := hcontrol s hcal hw (hlo.trans hN) (hlo.trans hM) (hlo.trans hL)
    (hh.trans_le hε₁) (hmn.trans_le hε₁) (hnl.trans_le hε₁) (hml.trans_le hε₁)
    hsmall hlarge hthin G (hm.separated_grid G.mesh G.width hthin)
  have hwit := d.gridWitness hK hm hlarge hthin
  rw [← hcal.mix]
  exact ⟨hwit⟩

/-- It suffices to control the aligned experiments for the original
small support class. The chain produces the conformal law for the same
correlation kernel that represents the given lattice limit. -/
theorem conformal_of_aligned_estimates
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hK : RepresentsSeparatedMoments μ K)
    (he : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
      (∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) →
        AlignedEstimates ν p μ Δ f) :
    IsConformallyCovariant Δ K := by
  have h : CosineObservationGridsInBall Δ μ (1/8) :=
    fun f hf hh => ⟨testVariance f, (he f hf hh).gridBound hμ hs hK hf hh⟩
  exact h.conformal (ν := ν) (by norm_num) hμ hs hK

end UniqueCFT.Observation.Spin
end
