module

public import UniqueCFT.Lattice.Collision.Parameter

/-!
# Physical experiments for collision windows

The input and model arrays can have different lattice spacings. Their
site doses and range are controlled before a dyadic cutoff is selected.
The even sampler only needs to land in the finite domain almost everywhere
on the measure used to test the moment.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation Observation.Collision Overlap Contact

universe u
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} {ν : CriticalState} {P C L l R T : ℝ} {N : ℕ}
    {a : ↥D → B} {b : ↥I → B} {μ : Measure (Point 2)}

/-- Deterministic conditions on the arrays and observation domain. -/
structure Experiment (ν : CriticalState) (C L l R T : ℝ) (a : ↥D → B) (b : ↥I → B)
    (μ : Measure (Point 2)) : Prop where
  domain : D.Nonempty
  support : ∀ᵐ x ∂μ, evenSite R x ∈ D
  volume_le : μ ≤ volume
  diameter : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * l
  model : Signal.Orthogonal a
  input : Signal.Orthogonal b
  modelDose : ∀ i, ‖a i‖ ^ 2 ≤ C / varianceScale ν R
  inputDose : ∀ i, ‖b i‖ ^ 2 ≤ C / varianceScale ν T
  interactions : ∀ u : ℝ, 0 < u → u ≤ l → 1 ≤ u * R → 1 ≤ u * T →
    InteractionRange a b (u * R) (L * (u * T))

namespace Experiment

variable (h : Experiment ν C L l R T a b μ)
include h

/-- Choose a finite sampler that agrees almost everywhere with the
globally defined, zero-extended signal. -/
theorem finite_sampler (hR : 0 < R) :
    ∃ r : Point 2 → ↥D, Measurable r ∧
      (∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) ∧
      ∀ σ, gridSignal ν R r σ =ᵐ[μ] field ν D R σ := by
  obtain ⟨i, hi⟩ := h.domain
  let f : Site → ↥D := fun j => if h : j ∈ D then ⟨j, h⟩ else ⟨i, hi⟩
  refine ⟨f ∘ evenSite R, (measurable_of_countable f).comp (evenSite_measurable R), ?_, ?_⟩
  · filter_upwards [h.support] with x hx
    simpa only [f, Function.comp_apply, dite_eq_left hx] using! evenSite_close hR x
  · intro σ
    filter_upwards [h.support] with x hx
    simp only [gridSignal, field, unit, Function.comp_apply, f, dite_eq_left hx,
      spinAt_mem hx, div_eq_mul_inv, mul_comm]

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] [IsFiniteMeasure μ]
    (p : Parameter.{u} ν P C L) (hl : 0 < l) (hδ : l ≤ p.δ)

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] [IsFiniteMeasure μ] in
private theorem range (u : ℝ) (hu : 0 < u) (hul : u ≤ l) (hR : 1 ≤ u * R) (hT : 1 ≤ u * T) :
    InteractionRange a b (u * R) (p.W * (u * T)) := by
  intro i j hij k m hk hm
  exact (h.interactions u hu hul hR hT i j hij k m hk hm).trans
    (mul_le_mul_of_nonneg_right p.width (zero_le_one.trans hT))

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] [IsFiniteMeasure μ] in
private theorem size (hl : 0 < l) : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ p.W * l :=
  h.diameter.mono fun _ hx => hx.mono fun _ he =>
    he.trans (mul_le_mul_of_nonneg_right p.width hl.le)

include hl hδ in
/-- The auxiliary observation on the entire test domain. -/
theorem full_window (hR : 1 ≤ l * R) (hT : 1 ≤ l * T) :
    Window (inputLaw b) (exteriorPrior a) (field ν D R) p.γ p.c p.K μ l := by
  obtain ⟨r, mr, hr, he⟩ := h.finite_sampler
    (pos_of_mul_pos_right (zero_lt_one.trans_le hR) hl.le)
  exact (p.windows hl hδ hR hT h.model h.input h.modelDose h.inputDose
    (h.range p l hl le_rfl hR hT) h.volume_le mr hr (h.size p hl)).congr he

/-- A finite cutoff only sets the required mesh size. -/
theorem dyadic_windows (hR : 1 ≤ (p.geometry hl hδ).s.width N * R)
    (hT : 1 ≤ (p.geometry hl hδ).s.width N * T) :
    (p.geometry hl hδ).Windows (inputLaw b) (exteriorPrior a) (field ν D R) μ p.c p.K N := by
  obtain ⟨r, mr, hr, he⟩ := h.finite_sampler
    (pos_of_mul_pos_right (zero_lt_one.trans_le hR) ((p.geometry hl hδ).s.width_pos _).le)
  have hw := GridWindows.dyadic (g := p.geometry hl hδ) p.windows p.diameter hδ hR hT h.model h.input
    h.modelDose h.inputDose (h.range p) h.volume_le mr hr (h.size p hl)
  exact Geometry.Windows.congr hw he

end Experiment
end UniqueCFT.Lattice.Collision
end
