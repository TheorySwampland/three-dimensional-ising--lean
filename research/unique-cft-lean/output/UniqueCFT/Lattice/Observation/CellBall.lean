module

public import UniqueCFT.Lattice.Observation.CellReadout

/-! Second-moment input for a measured test plus a Gaussian readout.
All the dependence on the field law is in the radial coefficient of
the two-point function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped RealInnerProductSpace

variable {s : Scale} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ u R B : ℝ} {f : Point 2 → ℝ}

/-- The volume of a three-dimensional sup-norm ball is 8u³. -/
theorem test_energy_le (hu : 0 ≤ u) (hb : ∀ x, |f x| ≤ B) (c : Point 2) :
    (∫ x in Metric.closedBall c u, f x ^ 2) ≤ (Real.sqrt (8 * B ^ 2)) ^ 2 * u ^ 3 := by
  have hvol : volume.real (Metric.closedBall c u) = (2 * u) ^ 3 := by
    rw [measureReal_def, Real.volume_pi_closedBall c hu, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hi : IntegrableOn (fun _ : Point 2 => B ^ 2) (Metric.closedBall c u) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  apply le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun x => sq_le_sq.mpr ((hb x).trans (le_abs_self B)))) (le_of_eq _)
  rw [setIntegral_const, hvol, smul_eq_mul, Real.sq_sqrt (by positivity)]
  ring

/-- The budget for the spin contribution and the Gaussian contribution. -/
def ballCost (K : CorrelationKernel) (Δ B : ℝ) : ℝ :=
  signalCost K Δ B + Real.sqrt (8 * B ^ 2)

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {Ω E : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {ρ : ∀ i, Measure (Ω i)} {W : ∀ i, Ω i → E i} {v : ∀ i, E i}
    {σ : ∀ i, Ω i → SpinConfiguration} {F G : ∀ i, Ω i → ℝ}

/-- A concrete source for the ball field in the limiting grid moment.
No independence between the signal and the noise is needed for this
second-moment estimate. -/
theorem limL2_ball (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hR : 0 < R)
    (hu : s.TestRadius u) (hβ : s.β = 3 - Δ)
    (P : ∀ n, Grid (mesh n)) (hm : Tendsto m l atTop)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (c : Point 2)
    (hσ : ∀ᶠ i in l, MeasurePreserving (σ i) (ρ i) ν.val.toMeasure)
    (hW : ∀ᶠ i in l, MeasurePreserving (W i) (ρ i) (stdGaussian (E i)))
    (hv : ∀ᶠ i in l, ‖v i‖ ^ 2 ≤ s.N ^ (2 * Δ - 3) *
      ∫ x in Metric.closedBall c u, f x ^ 2)
    (he : ∀ᶠ i in l, ∀ᵐ x ∂ρ i, F i x - G i x =
      readout ν p (P (m i)) R ((Metric.closedBall c u).indicator f) (σ i x) + ⟪v i, W i x⟫) :
    LimL2Bound l ρ (fun i x => F i x - G i x) (ballCost K Δ B * u ^ s.β) := by
  have hspin := (limL2_readout_sub_outside (ν := ν) hμ hs hK hlo hhi hR hu.pos P hm hf hb c).comp hσ
  rw [← hβ] at hspin
  refine LimL2Bound.of_signal_and_noise hu hβ hhi.le (Real.sqrt_nonneg _) hspin hW
    (v := v) ?_ ?_
  · filter_upwards [hv] with i hi
    exact hi.trans (mul_le_mul_of_nonneg_left (test_energy_le hu.pos.le hb c)
      (Real.rpow_nonneg s.N_pos.le _))
  · filter_upwards [he] with i hi
    filter_upwards [hi] with x hx
    simp only [Function.comp_apply, readout_sub_outside ν p _ R hf hb c u]
    exact hx

end UniqueCFT.Observation
end
