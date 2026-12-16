module

public import UniqueCFT.Selection.Loop.RollSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage through the fixed radius and time law. Uniform bounds
are needed only eventually, but survive at every admissible limit
point, so the resulting integrals can be compared a second time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Filter MeasureTheory
open scoped Topology

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem roll_dominated {D : ℝ} {F : ℕ → RollPoint → ℝ} {G : RollPoint → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) Q.rollLaw)
    (hu : ∀ᶠ n in atTop, ∀ a : RollPoint, OnArc a → ‖F n a‖ ≤ D)
    (hl : ∀ a : RollPoint, OnArc a → Tendsto (fun n => F n a) atTop (𝓝 (G a))) :
    Integrable G Q.rollLaw ∧ (∀ a : RollPoint, OnArc a → ‖G a‖ ≤ D) ∧
      Tendsto (fun n => ∫ a, F n a ∂Q.rollLaw) atTop (𝓝 (∫ a, G a ∂Q.rollLaw)) := by
  have := Q.rollLaw_finite
  have ht := (ae_onArc Q).mono hl
  have hb (a : RollPoint) (ha : OnArc a) : ‖G a‖ ≤ D :=
    le_of_tendsto (hl a ha).norm (hu.mono fun _ hh => hh a ha)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm ht) D
    ((ae_onArc Q).mono hb),hb,?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (.of_forall hm) (hu.mono fun _ hn => (ae_onArc Q).mono hn) (integrable_const _) ht

end UniqueCFT.Selection.Loop
end
