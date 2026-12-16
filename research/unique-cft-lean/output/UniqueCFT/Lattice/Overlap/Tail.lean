module

public import UniqueCFT.Lattice.Overlap.Pair
public import UniqueCFT.Lattice.Overlap.Dyadic

/-! Uniform removal of positions in a boundary layer. Once the moment
order and accuracy are fixed, the microscopic resolution and the allowed
volume of the removed set can be chosen before the two finite graphs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open Sampling (localVolume)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical ENNReal

universe uB

variable {ν : CriticalState} {C L c K δ γ l H : ℝ}
    {μ : Measure (Point 2)} [IsFiniteMeasure μ]

/-- If one position of an n-point configuration lies in a sufficiently
small measurable set, the squared norm of the posterior kernel on this
region is small uniformly over all admissible pairs of microscopic models. -/
theorem GridWindows.boundary_cutoff (hw : GridWindows.{uB} ν γ C L c K δ)
    (hC : 0 < C) (hL : 2 ≤ L) (hc : 0 < c) (hK : 1 ≤ K)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hsmall : l ≤ δ)
    (hm : μ ≤ localVolume H)
    (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * l)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℝ) (η : ℝ≥0∞), 0 < τ ∧ τ ≤ l ∧ 0 < η ∧
      ∀ {B : Type uB} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
        [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
        {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}
        {R T : ℝ} {r : Point 2 → ↥D},
        1 ≤ τ * R → 1 ≤ τ * T →
        Signal.Orthogonal v → Signal.Orthogonal a →
        (∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R) →
        (∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T) →
        (∀ u : ℝ, τ ≤ u → u ≤ 1 → InteractionRange v a (u * R) (L * (u * T))) →
        Measurable r → (∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) →
        ∀ S : Set (Point 2), MeasurableSet S → μ S ≤ η →
          (∫ z in Set.univ ×ˢ {x : Fin n → Point 2 | ∃ i, x i ∈ S},
            weightedMoment (exteriorPrior v z.1) (fun _ => 1) (gridSignal ν R r) z.2 ^ 2
              ∂(inputLaw a).prod (Measure.pi (fun _ => μ))) ≤ ε := by
  obtain ⟨θ, q, hθ, hθ₁, hq, hpair⟩ := exists_pair_control.{uB} ν hC hL
  obtain ⟨η, hη, htail⟩ := exists_boundary_cutoff (hq hm) K (Collision.dose γ c l) n hε
  have hτ := lt_min hl hθ
  refine ⟨min l θ, η, hτ, min_le_left _ _, hη, ?_⟩
  intro B instB innerB measB borB dimB D I v a R T r
    hR hT hv ha hv' ha' hvis mr hr S hS hs
  have hstep {R u : ℝ} (hR : 1 ≤ min l θ * R) (hu : min l θ ≤ u) : 1 ≤ u * R :=
    hR.trans (mul_le_mul_of_nonneg_right hu
      (pos_of_mul_pos_right (zero_lt_one.trans_le hR) hτ.le).le)
  have hwin := hw hl hsmall (hstep hR (min_le_left _ _)) (hstep hT (min_le_left _ _))
    hv ha hv' ha' (hvis l (min_le_left _ _) hl₁)
    (hm.trans Measure.restrict_le_self) mr hr hdiam
  have hp := hpair (hstep hR (min_le_right _ _)) (hstep hT (min_le_right _ _))
    hv ha hv' ha' (hvis θ (min_le_right _ _) hθ₁) hm hr
  exact (boundary_tail (measurable_exteriorPrior v) (exteriorPrior_nonneg v)
    (exteriorPrior_sum v) (measurable_gridSignal ν R mr) hc hK hwin
    (hq hm) hp n hS).trans (htail S hs)

end UniqueCFT.Overlap
end
