module

public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Detecting holomorphic families by evaluation

For a norm-continuous family it suffices to test complex differentiability
on a separating family of continuous linear maps. Morera's criterion
passes directly through the tests on every rectangle.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem map_wedgeIntegral (L : E →L[ℂ] F) {f : ℂ → E} (hf : Continuous f) (z w : ℂ) :
    L (wedgeIntegral z w f) = wedgeIntegral z w (L ∘ f) := by
  have hh : Continuous (fun t : ℝ => f (t + z.im * I)) := by fun_prop
  have hv : Continuous (fun t : ℝ => f (w.re + t * I)) := by fun_prop
  rw [wedgeIntegral, map_add, map_smul, ← L.intervalIntegral_comp_comm (hh.intervalIntegrable _ _),
    ← L.intervalIntegral_comp_comm (hv.intervalIntegrable _ _)]
  rfl

theorem differentiable_of_separating {ι : Type*} (L : ι → E →L[ℂ] F)
    (hL : ∀ x y : E, (∀ i, L i x = L i y) → x = y) {f : ℂ → E} (hf : Continuous f)
    (hd : ∀ i, Differentiable ℂ (L i ∘ f)) : Differentiable ℂ f := by
  refine differentiableOn_univ.mp
    ((isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
      ⟨?_, hf.continuousOn⟩)
  intro z w hzw
  apply hL
  intro i
  rw [map_neg, map_wedgeIntegral _ hf, map_wedgeIntegral _ hf]
  exact (hd i).differentiableOn.isConservativeOn z w hzw

end UniqueCFT.Modular
end
