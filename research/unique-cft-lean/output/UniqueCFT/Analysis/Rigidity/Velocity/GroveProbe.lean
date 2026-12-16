module

public import UniqueCFT.Analysis.Rigidity.Velocity.GrovePoints
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! A common logarithmic velocity for vector-valued probes.
In particular the image under a nonlinear map and the displacements
of all of its input points can be tested together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Filter LogBound
open scoped Topology RealInnerProductSpace Classical

variable {X E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι]

theorem probes (A : ι → X → E) (ha : ∀ i, AnalyticAt ℝ (A i) 0) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ x in 𝓝 (0:X), ∃ V : X,
      ∀ i, ‖fderiv ℝ (A i) x V - frequency (A i x) • A i x‖ ≤ C * ‖A i x‖ := by
  let b := stdOrthonormalBasis ℝ E
  let f : ι × Fin (Module.finrank ℝ E) → X → ℝ :=
    fun ij => (innerSL ℝ (b ij.2)) ∘ (A ij.1)
  have hf (i) : AnalyticAt ℝ (f i) 0 := ((innerSL ℝ (b i.2)).analyticAt _).comp (ha i.1)
  obtain ⟨C,hC,hv⟩ := tangent_closed X _ f hf
  have hh : ∀ᶠ x in 𝓝 (0:X), ∀ i, AnalyticAt ℝ (A i) x :=
    eventually_all.mpr fun i => (ha i).eventually_analyticAt
  let K : ℝ := Fintype.card (Fin (Module.finrank ℝ E)) * (C+1)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  filter_upwards [hv,hh] with x hx he
  obtain ⟨v,h⟩ := hx
  refine ⟨-v,fun i => ?_⟩
  rw [map_neg,frequency,neg_smul,neg_sub_neg,norm_sub_rev]
  refine (coordinate b (A i x) (fderiv ℝ (A i) x v) (zero_le_one.trans hC)
    (fun j => ?_)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (norm_nonneg _))
  have hy := h (i,j)
  change |fderiv ℝ ((innerSL ℝ (b j)) ∘ A i) x v - _| ≤ _ at hy
  rw [((innerSL ℝ (b j)).hasFDerivAt.comp x (he i).differentiableAt.hasFDerivAt).fderiv] at hy
  exact hy

end UniqueCFT.Rigidity.Velocity.Grove
end
