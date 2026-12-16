module

public import UniqueCFT.Conformal.Radial.ParityInsertion
public import UniqueCFT.Conformal.Radial.Descendant
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Exact parity of the first translation descendant. These identities
also hold for the total derivative before imposing a smoothness result. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

theorem deriv_involution (T : Space μ →ₗᵢ[ℝ] Space μ) (hT : ∀ x, T (T x) = x)
    (f : ℝ → Space μ) : T (deriv f 0) = deriv (fun t => T (f t)) 0 := by
  by_cases h : DifferentiableAt ℝ f 0
  · exact (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt).deriv.symm
  have hn : ¬DifferentiableAt ℝ (fun t => T (f t)) 0 := by
    intro hg
    have hu := T.toContinuousLinearMap.differentiableAt.comp 0 hg
    change DifferentiableAt ℝ (fun t => T (T (f t))) 0 at hu
    exact h (by simpa only [hT] using hu)
  rw [deriv_zero_of_not_differentiableAt h,deriv_zero_of_not_differentiableAt hn,map_zero]

theorem spin_descendant (d : ℝ) (v : Point 2) (x : Space μ) :
    spin hμ (descendant hμ hs d v x) = descendant hμ hs d v (spin hμ x) := by
  rw [descendant,descendant,deriv_involution _ (spin_twice hμ)]
  simp only [spin_fieldAt]

theorem invert_descendant (d : ℝ) (v : Point 2) (x : Space μ) :
    invert hμ (descendant hμ hs d v x) = -descendant hμ hs d v (invert hμ x) := by
  rw [descendant,descendant,deriv_involution _ (invert_twice hμ)]
  simp only [invert_fieldAt,← neg_smul]
  simpa only [neg_zero] using deriv_comp_neg
    (fun t : ℝ => fieldAt hμ hs d (invert hμ x) (t • v)) 0

theorem fieldAt_add (d : ℝ) (x y : Space μ) (v : Point 2) :
    fieldAt hμ hs d (x+y) v = fieldAt hμ hs d x v + fieldAt hμ hs d y v := by
  simp only [fieldAt,map_add,smul_add]

theorem descendant_add_spin (d : ℝ) (v : Point 2) (x : Space μ)
    (h : DifferentiableAt ℝ (fun s : ℝ => fieldAt hμ hs d x (s • v)) 0) :
    descendant hμ hs d v (x+spin hμ x) =
      descendant hμ hs d v x + spin hμ (descendant hμ hs d v x) := by
  have hs' := (spin hμ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
  refine HasDerivAt.deriv ?_
  refine (h.hasDerivAt.add hs').congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun t => by
    change fieldAt hμ hs d (x+spin hμ x) (t • v) =
      fieldAt hμ hs d x (t • v) + spin hμ (fieldAt hμ hs d x (t • v))
    rw [fieldAt_add,spin_fieldAt]

end UniqueCFT.Radial
end
