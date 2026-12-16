module

public import UniqueCFT.Lattice.Sharp.Separator
public import UniqueCFT.Lattice.Sharp.Cell
public import UniqueCFT.Observation.MaskReadout

/-! Reduction of the projected posterior pairing to a fixed number of
Gaussian coordinates. The orthogonal complement contributes no factor. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Observation Mixing Sharp
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open scoped Classical

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Fintype X]

theorem posteriorProduct_isometry (e : F →ₗᵢ[ℝ] E) (p : X → ℝ) (S : X → F)
    (u v : X → ℝ) :
    (∫ y, posteriorProduct p (e ∘ S) u v y ∂stdGaussian E) =
      ∫ y, posteriorProduct p S u v y ∂stdGaussian F := by
  have hm : Measurable (posteriorProduct p S u v) :=
    ((Mixture.continuous_density _ _).measurable.mul
      (Mixture.continuous_density _ _).measurable).div
      (Mixture.continuous_density _ _).measurable
  conv_rhs =>
    rw [← (measurePreserving_readProjection e).map_eq,
      integral_map (readProjection e).continuous.aemeasurable hm.aestronglyMeasurable]
  simp only [posteriorProduct, Mixture.density_readProjection]

variable {D : Finset Site} {o : Site} {r R : ℕ} {A H : Finset ↥D}
    {L K : ℝ} {u v : (↥D → Bool) → ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι → ↥D) {w : ι → E}

theorem pairing_gap_cells {π : ι → κ} {α : ℝ}
    (hπ : Function.Surjective π) (hw : Signal.Orthogonal w)
    (hα : ∀ i, ‖w i‖ = α) (ha' : 0 < α) (hr : r < R)
    (ha : A ⊆ inside D o r) (hh : H ⊆ outside D o R)
    (hu : SpinLocal A u) (hv : SpinLocal H v) (hu' : ∀ σ, |u σ| ≤ 1) (hv' : ∀ σ, |v σ| ≤ 1)
    (hL : ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L)
    (hK : RpowBound (stdGaussian E) (Mixture.density (Gibbs.gridPrior D)
      (fun σ => Real.sqrt 2 • Signal.linear w (Gibbs.spin a) σ)) 2 K) :
    |(∑ σ, Gibbs.gridPrior D σ * u σ * v σ) -
      ∫ y, posteriorProduct (Gibbs.gridPrior D) (readout π α (Gibbs.spin a)) u v y
        ∂stdGaussian (EuclideanSpace ℝ κ)| ≤
      Real.exp L * (∫ g, bandCost D o r R g ∂fieldLaw a w) +
        3 * Real.sqrt (2 * Real.sqrt (overlapError (Gibbs.gridPrior D)
          (Signal.linear w (Gibbs.spin a)) (Signal.linear w (smooth π (Gibbs.spin a)))) *
          Real.sqrt K) := by
  rw [← posteriorProduct_isometry (cellEmbedding hπ hw hα ha'),
    cellEmbedding_readout _ hπ hw hα ha']
  exact pairing_gap_projected a hw hr ha hh hu hv hu' hv' hL
    (smooth_projects _ hw hα π) hK

end UniqueCFT.Transfer
end
