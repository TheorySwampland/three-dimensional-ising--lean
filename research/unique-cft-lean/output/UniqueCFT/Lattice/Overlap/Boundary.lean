module

public import UniqueCFT.Observation.Overlap.Thin
public import UniqueCFT.Observation.Overlap.Pair
public import UniqueCFT.Observation.ConcentrationMoment
public import UniqueCFT.Lattice.Even.Integral

/-! Boundary-layer removal in three dimensions. A deterministic
covariance estimate and an averaged square exponential estimate for the
posterior mean yield an integrable pair majorant whenever γ < 3/4. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open Filter MeasureTheory QFTInfra.Foundation Observation Observation.Mixture
open Sampling (localVolume)
open scoped Topology

/-- The fourth-moment input contributes the constant term. The only
singularity is the square of the conditional covariance envelope. -/
def powerEnvelope (γ D C : ℝ) (x : Fin 2 → Point 2) : ℝ :=
  4 * D ^ 2 * (1 + (‖x 1 - x 0‖ ^ (-(2 * γ))) ^ 2) + 2 * C

/-- The strict upper exponent is exactly what permits the square of
the dominating covariance to be integrated up to the diagonal. -/
theorem integrable_powerEnvelope {γ : ℝ} (hγ : γ < 3 / 4) (D C R : ℝ) :
    Integrable (powerEnvelope γ D C) (Measure.pi (fun _ => localVolume R)) := by
  have hi := (measurePreserving_finTwoArrow (localVolume R)).integrable_comp_of_integrable
    (Sampling.integrable_difference_rpow (α := 4 * γ) (by linarith) R)
  have he (x : Fin 2 → Point 2) :
      (‖x 1 - x 0‖ ^ (-(2 * γ))) ^ 2 = ‖x 1 - x 0‖ ^ (-(4 * γ)) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat,
      show -(2 * γ) * 2 = -(4 * γ) by ring]
  unfold powerEnvelope
  simp_rw [he]
  exact (((integrable_const (1 : ℝ)).add hi).const_mul _).add (integrable_const _)

/-- A common, lattice-independent cost tends to zero for every family
of thin subsets of a bounded observation region. -/
theorem tendsto_power_boundary {ι : Type*} {l : Filter ι} {S : ι → Set (Point 2)}
    {R γ : ℝ} (hγ : γ < 3 / 4)
    (hS : Tendsto (fun i => localVolume R (S i)) l (𝓝 0))
    (D C a K : ℝ) {m : ℕ} (c : Fin m → ℝ) :
    Tendsto (fun i => boundaryCost (localVolume R) (powerEnvelope γ D C) a K c (S i))
      l (𝓝 0) :=
  tendsto_boundaryCost (integrable_powerEnvelope hγ D C R) hS a K c

variable {B Ω : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {m : ℕ} {κ : Fin (m + 1) → Measure (Point 2)}
    [∀ i, SigmaFinite (κ i)] {ξ : Ω → Point 2 → ℝ} {p A : B → Ω → ℝ}
    {γ D R a t N K : ℝ} {c : Fin m → ℝ}

/-- The bound is uniform in all finite spin models satisfying the same
exterior estimates. Only the zeroth label lies in the boundary layer. -/
theorem power_boundary_bound (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)
    (mA : ∀ s, Measurable (fun b => A b s)) (hA : ∀ b s, |A b s| ≤ a)
    (mξ : ∀ s, Measurable (ξ s))
    (hξ : ∀ i s u, Integrable (fun y => ξ s y * ξ u y) (κ i))
    (hc : ∀ i, 0 < c i) (hK : 1 ≤ K)
    (hpos : ∀ i, (∫ z, Real.exp (c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2)
      ∂replicaLaw ρ p p) ≤ K)
    (hneg : ∀ i, (∫ z, Real.exp (-(c i * windowProduct (κ i.succ) ξ z.2.1 z.2.2))
      ∂replicaLaw ρ p p) ≤ K)
    (hγ : γ < 3 / 4) (ht : 0 < t)
    (hmean : ∀ᵐ y ∂localVolume R, SquareExpBound ρ (fun b => signalMean (p b) ξ y) t N)
    (hcov : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => localVolume R), ∀ᵐ b ∂ρ,
      |signalCovariance (p b) ξ x| ≤ D * (1 + ‖x 1 - x 0‖ ^ (-(2 * γ))))
    {S : Set (Point 2)} (hS : κ 0 = (localVolume R).restrict S) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi κ ∂ρ) ≤
      boundaryCost (localVolume R) (powerEnvelope γ D (4 * N / t ^ 2)) a K c S := by
  apply collision_le_boundaryCost mp hp hp1 mA hA mξ hξ hc hK hpos hneg
    (integrable_powerEnvelope hγ _ _ R) _ hS
  exact pair_majorant_of_fourth (t := fun x => ‖x 1 - x 0‖ ^ (-(2 * γ)))
    (hmean.mono fun _ h => h.fourth ht) hcov

end UniqueCFT.Overlap
end
