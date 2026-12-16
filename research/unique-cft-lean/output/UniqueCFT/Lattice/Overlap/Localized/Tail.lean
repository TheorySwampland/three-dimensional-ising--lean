module

public import UniqueCFT.Lattice.Overlap.Localized.Pair
public import UniqueCFT.Lattice.Overlap.Dyadic

/-! Boundary removal with only local dose bounds. The intermediate
truncation radius is chosen at most equal to the patch width, before
specifying the lattice resolutions or the removed set. -/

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
theorem LocalWindows.boundary_cutoff (hw : LocalWindows.{uB} ν γ C L c K δ)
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
        (∀ᵐ x ∂μ, SiteDose ν C l R T v a (r x)) →
        (∀ u : ℝ, τ ≤ u → u ≤ l → InteractionRange v a (u * R) (L * (u * T))) →
        Measurable r → (∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) →
        ∀ S : Set (Point 2), MeasurableSet S → μ S ≤ η →
          (∫ z in Set.univ ×ˢ {x : Fin n → Point 2 | ∃ i, x i ∈ S},
            weightedMoment (exteriorPrior v z.1) (fun _ => 1) (gridSignal ν R r) z.2 ^ 2
              ∂(inputLaw a).prod (Measure.pi (fun _ => μ))) ≤ ε := by
  obtain ⟨θ, q, hθ, hθ₁, hq, hpair⟩ := exists_local_pair_control.{uB} ν hC hL hl hl₁
  obtain ⟨η, hη, htail⟩ := exists_boundary_cutoff (hq hm) K (Collision.dose γ c l) n hε
  refine ⟨θ, η, hθ, hθ₁, hη, ?_⟩
  intro B instB innerB measB borB dimB D I v a R T r
    hR hT hv ha hdose hvis mr hr S hS hs
  have hR' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hθ.le
  have hT' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hθ.le
  have hwin := hw hl hsmall (hR.trans (mul_le_mul_of_nonneg_right hθ₁ hR'.le))
    (hT.trans (mul_le_mul_of_nonneg_right hθ₁ hT'.le))
    hv ha hdose (hvis l hθ₁ le_rfl) (hm.trans Measure.restrict_le_self) mr hr hdiam
  have hp := hpair hR hT hv ha (hdose.mono fun _ hx => hx.mono hR' hθ₁)
    (hvis θ le_rfl hθ₁) hm hr
  exact (boundary_tail (measurable_exteriorPrior v) (exteriorPrior_nonneg v)
    (exteriorPrior_sum v) (measurable_gridSignal ν R mr) hc hK hwin
    (hq hm) hp n hS).trans (htail S hs)

end UniqueCFT.Overlap
end

