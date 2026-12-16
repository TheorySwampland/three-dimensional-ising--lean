module

public import UniqueCFT.Conformal.ObservationBoundBox
public import UniqueCFT.Observation.CellLawDensity

/-! A log contrast under the law of a third noisy signal. Passing to
the true critical state uses no lower bound for the individual atom
weights or likelihoods, and a cofinal set of free boxes suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory ProbabilityTheory Filter Mixture QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : CriticalState) (S : Finset Site) (U V W : Pattern S → E) {A : ℝ}

theorem log_density_bound_of_frequent_grid
    (hb : ∃ᶠ r in atTop, ∀ hS : S ⊆ box r,
      let q := Gibbs.gridPrior (box r)
      L2Bound (densityMeasure (stdGaussian E) (density q (U ∘ boxPattern hS)))
        (fun y => Real.log (density q (W ∘ boxPattern hS) y) -
          Real.log (density q (V ∘ boxPattern hS) y)) A) :
    L2Bound (densityMeasure (stdGaussian E) (density (mass ν S) U))
      (fun y => Real.log (density (mass ν S) W y) - Real.log (density (mass ν S) V y)) A := by
  let p (r : ℕ) := boxCylinderProbability criticalBeta r S
  let f (r : ℕ) (y : E) := Real.log (density (p r) W y) - Real.log (density (p r) V y)
  have ht (Z : Pattern S → E) (y : E) :
      Tendsto (fun r => density (p r) Z y) atTop (𝓝 (density (mass ν S) Z y)) :=
    tendsto_finsetSum _ fun ρ _ => (tendsto_box_mass ν S ρ).mul_const _
  have hl (Z : Pattern S → E) (y : E) :
      Tendsto (fun r => Real.log (density (p r) Z y)) atTop
        (𝓝 (Real.log (density (mass ν S) Z y))) :=
    (ht Z y).log (density_pos _ _ (mass_nonneg ν S) (mass_sum ν S) y).ne'
  refine L2Bound.of_density_limit (q := fun r => density (p r) U) (f := f)
    (isDensity _ _ (mass_nonneg ν S) (mass_sum ν S))
    (((continuous_density _ _).measurable.log).sub (continuous_density _ _).measurable.log)
    (fun _ => ((continuous_density _ _).measurable.log).sub (continuous_density _ _).measurable.log)
    (fun _ => (continuous_density _ _).measurable) (ht U)
    (fun y => (hl W y).sub (hl V y)) ?_
  refine (hb.and_eventually (eventually_subset_box S)).mono fun r h => ?_
  refine ⟨isDensity _ _ (boxCylinder_nonneg h.2) (boxCylinder_sum h.2), ?_⟩
  simp only [p, f, boxCylinder_eq_pushMass h.2, density_pushMass]
  exact h.1 h.2

theorem log_density_bound_of_grid
    (hb : ∀ᶠ r in atTop, ∀ hS : S ⊆ box r,
      let q := Gibbs.gridPrior (box r)
      L2Bound (densityMeasure (stdGaussian E) (density q (U ∘ boxPattern hS)))
        (fun y => Real.log (density q (W ∘ boxPattern hS) y) -
          Real.log (density q (V ∘ boxPattern hS) y)) A) :
    L2Bound (densityMeasure (stdGaussian E) (density (mass ν S) U))
      (fun y => Real.log (density (mass ν S) W y) - Real.log (density (mass ν S) V y)) A :=
  log_density_bound_of_frequent_grid ν S U V W hb.frequently

end UniqueCFT.Observation.Spin
end
