module

public import UniqueCFT.Lattice.Overlap.Exterior
public import UniqueCFT.Observation.Overlap.Tail

/-! A common integrable pair envelope for the sampled posterior. The
position law can be any submeasure of bounded-region volume. In particular
the sampler needs to be accurate only almost everywhere in that region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open Sampling (localVolume)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

theorem integrable_powerEnvelope_of_le {μ : Measure (Point 2)} [IsFiniteMeasure μ]
    {R γ : ℝ} (hμ : μ ≤ localVolume R) (hγ : γ < 3 / 4) (D C : ℝ) :
    Integrable (powerEnvelope γ D C) (Measure.pi (fun _ => μ)) := by
  have hi := (measurePreserving_finTwoArrow μ).integrable_comp_of_integrable
    ((Sampling.integrable_difference_rpow (α := 4 * γ) (by linarith) R).mono_measure
      (Measure.prod_mono hμ hμ))
  have he (x : Fin 2 → Point 2) :
      (‖x 1 - x 0‖ ^ (-(2 * γ))) ^ 2 = ‖x 1 - x 0‖ ^ (-(4 * γ)) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat,
      show -(2 * γ) * 2 = -(4 * γ) by ring]
  unfold powerEnvelope
  simp_rw [he]
  exact (((integrable_const (1 : ℝ)).add hi).const_mul _).add (integrable_const _)

/-- The same function q works for both grid resolutions and all report
spaces. Its integral does not depend on either of the microscopic domains. -/
def PairControl (ν : CriticalState) (C L δ : ℝ) (q : (Fin 2 → Point 2) → ℝ) : Prop :=
  ∀ {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B} {R T H : ℝ}
    {μ : Measure (Point 2)} [IsFiniteMeasure μ] {r : Point 2 → ↥D},
    1 ≤ δ * R → 1 ≤ δ * T →
    Signal.Orthogonal v → Signal.Orthogonal a →
    (∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R) →
    (∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T) →
    InteractionRange v a (δ * R) (L * (δ * T)) →
    μ ≤ localVolume H →
    (∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) →
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => μ),
      (∫ b, weightedMoment (exteriorPrior v b) (fun _ => 1) (gridSignal ν R r) x ^ 2
        ∂inputLaw a) ≤ q x

universe uB

/-- All constants are chosen before the observation geometry is restricted
to a thin set. The position measure is allowed to have a rough boundary. -/
theorem exists_pair_control (ν : CriticalState) {C L : ℝ} (hC : 0 < C) (hL : 2 ≤ L) :
    ∃ (δ : ℝ) (q : (Fin 2 → Point 2) → ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (∀ {μ : Measure (Point 2)} [IsFiniteMeasure μ] {H : ℝ}, μ ≤ localVolume H →
        Integrable q (Measure.pi (fun _ => μ))) ∧ PairControl.{uB} ν C L δ q := by
  obtain ⟨δ, t, N, hδ, hδ', ht, hmean⟩ := exists_grid_means.{uB} ν hC hL
  obtain ⟨α, γ, A, hα, hαγ, hγ, hA, hf, _⟩ := sliding_and_dose ν
  obtain ⟨M, _, hb⟩ := sampled_envelope (ν := ν) (γ := γ)
    (by linarith) hA (fun s R hs hR => (hf s R hs hR).1)
  refine ⟨δ, powerEnvelope γ M (4 * N / t ^ 2), hδ, hδ',
    fun hμ => integrable_powerEnvelope_of_le hμ hγ _ _, ?_⟩
  intro B instB innerB measB borB dimB D I v a R T H μ instμ r
    hR hT hv ha hv' ha' hvis hm hr
  have hR' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hδ.le
  have hr₀ := hR.trans (mul_le_of_le_one_left hR'.le hδ')
  have h₁ := hmean hR hT hv ha hv' ha' hvis r
  apply pair_majorant_of_fourth (t := fun x => ‖x 1 - x 0‖ ^ (-(2 * γ)))
    (Filter.Eventually.of_forall fun x => (h₁ x).fourth ht)
  have hxy : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => μ), x 0 ≠ x 1 := by
    have hfull := ((Sampling.ae_pair H).mono fun _ h => h.1).filter_mono
      (ae_mono (Measure.prod_mono hm hm))
    exact (measurePreserving_finTwoArrow μ).quasiMeasurePreserving.ae hfull
  filter_upwards [hxy, (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 2 => μ) 0).ae hr, (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 2 => μ) 1).ae hr] with x hx h₀ h₁
  refine Filter.Eventually.of_forall fun b => ?_
  rw [exteriorPrior_eq hv]
  exact (gridSignal_covariance_le ν R r _ x).trans (hb R hr₀ _ _ hx _ _ h₀ h₁)

end UniqueCFT.Overlap
end
