module

public import UniqueCFT.Lattice.Overlap.Mean
public import UniqueCFT.Observation.Collision.Window

/-! Common constants for ordinary and exceptional windows on a finite
three-dimensional grid. The exterior law is arbitrary. The moments in
the hypotheses concern the actual readouts and their conditional priors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation IsingI
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Sampling (localVolume)
open scoped Classical

/-- One exponent simultaneously permits the auxiliary observations and
the integration of the squared covariance up to the diagonal. -/
theorem sliding_dose_envelope (ν : CriticalState) :
    ∃ α γ A C : ℝ, 1 / 2 < α ∧ α < γ ∧ γ < 3 / 4 ∧ 0 < A ∧ 0 < C ∧
      (∀ s R : ℝ, 1 ≤ s → s ≤ R →
        A⁻¹ * (s / R) ^ γ ≤
          Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊) ∧
        Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊) ≤
          A * (s / R) ^ α) ∧ DoseBound ν γ ∧ GridEnvelope ν γ C := by
  obtain ⟨α, γ, A, hα, hαγ, hγ, hA, h, hd⟩ := sliding_and_dose ν
  obtain ⟨C, hC, he⟩ := gridSignal_envelope (ν := ν) (γ := γ)
    (by linarith) hA (fun s R hs hR => (h s R hs hR).1)
  exact ⟨α, γ, A, C, hα, hαγ, hγ, hA, hC, h, hd, he⟩

variable {B : Type*} [MeasurableSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {D : Finset Site} {R L γ C a d t N K : ℝ}
    {m : ℕ} {κ : Fin (m + 1) → Measure (Point 2)} [∀ i, IsFiniteMeasure (κ i)]
    {r : Point 2 → ↥D} {p A : B → (↥D → Bool) → ℝ} {w : Fin m → ℝ}

/-- The exceptional window no longer requires its own exponential
replica moment. It is allowed to be any subset of the observation ball.
In particular its shape need not have a regular boundary. -/
theorem GridEnvelope.boundary (he : GridEnvelope ν γ C) (hγ : γ < 3 / 4)
    (hR : 1 ≤ R) (mr : Measurable r)
    (hr : ∀ᵐ x ∂localVolume L, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    (mp : ∀ σ, Measurable (fun b => p b σ))
    (hp : ∀ b, ∃ g, p b = Gibbs.prior (Harnack.coupling (Grid.graph D)) g)
    (mA : ∀ σ, Measurable (fun b => A b σ)) (hA : ∀ b σ, |A b σ| ≤ a)
    (hd : 0 < d) (hK : 1 ≤ K)
    (hw : ∀ i, Collision.Window ρ p (gridSignal ν R r) γ d K (κ i.succ) (w i))
    (ht : 0 < t)
    (hmean : ∀ᵐ y ∂localVolume L,
      SquareExpBound ρ (fun b => signalMean (p b) (gridSignal ν R r) y) t N)
    {S : Set (Point 2)} (hS : κ 0 = (localVolume L).restrict S) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) (gridSignal ν R r) x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      boundaryCost (localVolume L) (powerEnvelope γ C (4 * N / t ^ 2)) a K
        (fun i => Collision.dose γ d (w i)) S := by
  have h₀ (b : B) (σ) : 0 ≤ p b σ := by
    obtain ⟨g, hg⟩ := hp b
    rw [hg]
    exact Gibbs.prior_nonneg _ _ _
  have h₁ (b : B) : ∑ σ, p b σ = 1 := by
    obtain ⟨g, hg⟩ := hp b
    rw [hg]
    exact Gibbs.prior_sum _ _
  apply power_boundary_bound mp h₀ h₁ mA hA (measurable_gridSignal ν R mr)
    (fun i => integrable_gridSignal ν R mr (κ i))
    (fun i => Collision.dose_pos hd (hw i).pos) hK
    (fun i => (hw i).moment.pos.2) (fun i => (hw i).moment.neg.2)
    hγ ht hmean _ hS
  filter_upwards [he R hR L r hr] with x hx
  refine Filter.Eventually.of_forall fun b => ?_
  obtain ⟨g, hg⟩ := hp b
  rw [hg]
  exact hx g

end UniqueCFT.Overlap
end
