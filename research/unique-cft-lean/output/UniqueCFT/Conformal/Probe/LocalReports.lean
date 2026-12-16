module

public import UniqueCFT.Conformal.Probe.Quiet
public import UniqueCFT.Conformal.Probe.Subwindow
public import UniqueCFT.Lattice.Overlap.Localized.Definition
import Mathlib.Tactic.Linarith

/-! Physical data needed on one observation patch. The model and
input can have arbitrarily strong observations elsewhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation Signal Overlap Lattice.Collision

universe u
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} {a : ↥D → B} {b : ↥I → B}
    {ν : CriticalState} {C L w R T P : ℝ} {V : Set (Point 2)}

/-- Deterministic geometry and weights in the target coordinates.
Only the model sites close to the observation and the input sites
visible to those sites require a dose bound. -/
structure LocalReports (ν : CriticalState) (C L w : ℝ) (V : Set (Point 2)) (R T : ℝ)
    (a : ↥D → B) (b : ↥I → B) : Prop where
  domain : D.Nonempty
  support : ∀ᵐ x ∂volume.restrict V, evenSite R x ∈ D
  diameter : ∀ᵐ x ∂volume.restrict V, ∀ᵐ y ∂volume.restrict V, ‖y - x‖ ≤ L * w
  model : Signal.Orthogonal a
  input : Signal.Orthogonal b
  dose : ∀ᵐ x ∂volume.restrict V, ∀ hx : evenSite R x ∈ D,
    SiteDose ν C w R T a b ⟨evenSite R x, hx⟩
  interactions : ∀ u : ℝ, 0 < u → 1 ≤ u * R → 1 ≤ u * T →
    InteractionRange a b (u * R) (L * (u * T))

namespace LocalReports

variable (h : LocalReports ν C L w V R T a b)
    (p : Parameter.{u} ν P C L)

include h

theorem finite_sampler (hR : 0 < R) :
    ∃ s : Point 2 → ↥D, Measurable s ∧
      (∀ᵐ x ∂volume.restrict V, ‖latticePoint R⁻¹ (s x).val - x‖ ≤ R⁻¹) ∧
      (∀ᵐ x ∂volume.restrict V, SiteDose ν C w R T a b (s x)) ∧
      ∀ σ, gridSignal ν R s σ =ᵐ[volume.restrict V] field ν D R σ := by
  obtain ⟨i, hi⟩ := h.domain
  let f : Site → ↥D := fun j => if hj : j ∈ D then ⟨j, hj⟩ else ⟨i, hi⟩
  refine ⟨f ∘ evenSite R, (measurable_of_countable f).comp (evenSite_measurable R), ?_, ?_, ?_⟩
  · filter_upwards [h.support] with x hx
    simpa only [f, Function.comp_apply, dite_eq_left hx] using! evenSite_close hR x
  · filter_upwards [h.support, h.dose] with x hx hd
    simpa only [f, Function.comp_apply, dite_eq_left hx] using hd hx
  · intro σ
    filter_upwards [h.support] with x hx
    simp only [gridSignal, field, unit, Function.comp_apply, f, dite_eq_left hx,
      Contact.spinAt_mem hx, div_eq_mul_inv, mul_comm]

theorem wide_diameter (hw : 0 < w) :
    ∀ᵐ x ∂volume.restrict V, ∀ᵐ y ∂volume.restrict V, ‖y - x‖ ≤ p.W * w :=
  h.diameter.mono fun _ hx => hx.mono fun _ hy =>
    hy.trans (mul_le_mul_of_nonneg_right p.width hw.le)

theorem range {r : ℝ} (hr : 0 < r) (hR : 1 ≤ r * R) (hT : 1 ≤ r * T)
    (u : ℝ) (hu : r ≤ u) : InteractionRange a b (u * R) (p.W * (u * T)) := by
  have hr' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hr.le
  have ht' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hr.le
  have hi := h.interactions u (hr.trans_le hu)
    (hR.trans (mul_le_mul_of_nonneg_right hu hr'.le))
    (hT.trans (mul_le_mul_of_nonneg_right hu ht'.le))
  intro x y hxy i j hx hy
  exact (hi x y hxy i j hx hy).trans
    (mul_le_mul_of_nonneg_right p.width (mul_nonneg (hr.le.trans hu) ht'.le))

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [IsFiniteMeasure (volume.restrict V)]
    (hloc : LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ)
    (hw : 0 < w) (hδ : w ≤ p.δ)

include hloc

theorem subwindow {r : ℝ} (hr : 0 < r) (hR : 1 ≤ r * R) (hT : 1 ≤ r * T) :
    Subwindow (inputLaw b) (exteriorPrior a) (field ν D R) (volume.restrict V)
      (p.geometry hw hδ).s p.c p.K p.W r := by
  have hr' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hr.le
  have ht' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hr.le
  obtain ⟨s, ms, hs, hd, he⟩ := h.finite_sampler hr'
  refine ⟨h.wide_diameter p hw, ?_⟩
  intro u hu hu' S hS
  have hwin := hloc (hr.trans_le hu) (hu'.trans hδ)
    (hR.trans (mul_le_mul_of_nonneg_right hu hr'.le))
    (hT.trans (mul_le_mul_of_nonneg_right hu ht'.le)) h.model h.input
    (ae_restrict_of_ae (hd.mono fun _ hx => hx.mono hr' hu'))
    (h.range p hr hR hT u hu) (Measure.restrict_le_self.trans Measure.restrict_le_self)
    ms (ae_restrict_of_ae hs) hS
  exact hwin.congr (fun σ => ae_restrict_of_ae (he σ))

include hw hδ in
theorem window (hR : 1 ≤ w * R) (hT : 1 ≤ w * T) :
    Observation.Collision.Window (inputLaw b) (exteriorPrior a) (field ν D R)
      p.γ p.c p.K (volume.restrict V) w :=
  (h.subwindow p hloc hw hδ hw hR hT).full le_rfl

end LocalReports
end UniqueCFT.Probe
end
