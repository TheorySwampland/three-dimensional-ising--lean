module

public import UniqueCFT.Lattice.Contact.HitField
public import UniqueCFT.Lattice.Observation.ContractField

/-! A local decomposition of one fixed field law into exterior and
restored observations. Only deterministic geometric conditions on
the two signal arrays and the law of the update are required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Overlap Erasure Mixture
open scoped RealInnerProductSpace

/-- The report spaces, input grid, active sites and local scales may
depend on the chosen patch. The law before terminal contraction is fixed. -/
inductive LocalReport (ν : CriticalState) (D : Finset Site) (μ : Measure (↥D → ℝ))
    (P : Finset ↥D) (m : ↥D) (n : ℕ) (L d p : ℝ) : Prop where
  | mk {B E : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      {I : Finset Site} {S : Finset ↥D} {U : Finset ↥I} {H : B → ↥D → ℝ}
      {v : ↥D → B} {a : ↥I → B} {w : ↥S → E} {u : ↥U → E} {s t : ℝ}
      (hs : 1 ≤ s) (ht : 1 ≤ t)
      (mH : ∀ j, Measurable fun b => H b j)
      (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
      (hw : Signal.Orthogonal w) (hu : Signal.Orthogonal u)
      (hvis : InteractionRange v a s (L * t))
      (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * s)
      (hdiam' : ∀ i j : ↥U, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ L * t)
      (hm : ∀ i, ‖v i‖ ^ 2 + 2 * p * ‖extendDirection w i‖ ^ 2 ≤ d / varianceScale ν s)
      (hi : ∀ k, ‖a k‖ ^ 2 + ‖extendDirection u k‖ ^ 2 ≤ d / varianceScale ν t)
      (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
      (hH : ∀ i ∈ S, ∀ j : ↥D, latticeRadius (j.val - i.val) < ⌊s⌋₊ →
        ∀ b, H b j = ⟪v j, b⟫)
      (hzero : ∀ b, ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → H b i = 0)
      (hμ : μ = (densityMeasure ((inputLaw a).prod (stdGaussian E))
        (conditionalDensity (exteriorPrior a) (Signal.linear u (spin (Subtype.val : ↥U → ↥I))))).map
          (updated H (Subtype.val : ↥S → ↥D) w))

end UniqueCFT.Observation.Gibbs
end
