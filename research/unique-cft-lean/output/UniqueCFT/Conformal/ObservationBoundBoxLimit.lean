module

public import UniqueCFT.Conformal.ObservationBoundBox
public import UniqueCFT.Observation.CellLawLimit

/-! Uniform first-moment bounds for a fixed support and independent
noise pass to the physical law. Only continuity at its marginal is
needed, so the test may use a posterior computed from that marginal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology

variable {X : Type*} [MeasurableSpace X] (ν : CriticalState) (S : Finset Site)
  (μ : Measure X) [SFinite μ] (F : (Pattern S → ℝ) → Pattern S × X → ℝ) {B : ℝ}

theorem integrable_limit_of_box
    (hm : ∀ p, Measurable (F p))
    (hc : ∀ t, ContinuousAt (fun p => F p t) (mass ν S))
    (hb : ∀ᶠ r in atTop, let p := boxCylinderProbability criticalBeta r S
      Integrable (F p) ((finiteLaw p).prod μ) ∧
        (∫ t, |F p t| ∂(finiteLaw p).prod μ) ≤ B) :
    Integrable (F (mass ν S)) ((finiteLaw (mass ν S)).prod μ) ∧
      (∫ t, |F (mass ν S) t| ∂(finiteLaw (mass ν S)).prod μ) ≤ B := by
  have ht : Tendsto (fun r => boxCylinderProbability criticalBeta r S) atTop (𝓝 (mass ν S)) :=
    tendsto_pi_nhds.mpr (tendsto_box_mass ν S)
  exact integrable_limit_finiteLaw μ (f := fun r => F (boxCylinderProbability criticalBeta r S))
    (tendsto_box_mass ν S) (fun _ => hm _) (hm _) (fun t => (hc t).tendsto.comp ht) hb

/-- An estimate on the original spin sample suffices. -/
theorem integrable_limit_of_grid
    (hm : ∀ p, Measurable (F p))
    (hc : ∀ t, ContinuousAt (fun p => F p t) (mass ν S))
    (hb : ∀ᶠ r in atTop, ∀ hS : S ⊆ box r,
      let p := boxCylinderProbability criticalBeta r S
      let G := fun x : BoxConfig r × X => F p (boxPattern hS x.1, x.2)
      Integrable G ((finiteLaw (Gibbs.gridPrior (box r))).prod μ) ∧
        (∫ x, |G x| ∂(finiteLaw (Gibbs.gridPrior (box r))).prod μ) ≤ B) :
    Integrable (F (mass ν S)) ((finiteLaw (mass ν S)).prod μ) ∧
      (∫ t, |F (mass ν S) t| ∂(finiteLaw (mass ν S)).prod μ) ≤ B := by
  apply integrable_limit_of_box ν S μ F hm hc
  filter_upwards [hb, eventually_subset_box S] with r h hS
  have hp := (measurePreserving_boxPattern hS).prod (MeasurePreserving.id μ)
  have hf := hm (boxCylinderProbability criticalBeta r S)
  have habs : Measurable (fun t => |F (boxCylinderProbability criticalBeta r S) t|) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  dsimp only
  rw [← hp.map_eq, integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable habs.aestronglyMeasurable]
  exact h hS

end UniqueCFT.Observation.Spin
end
