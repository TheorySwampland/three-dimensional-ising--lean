module

public import UniqueCFT.Analysis.Modular.Scalar
public import UniqueCFT.Analysis.Modular.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-! Complex continuous multipliers on the compact interval of the
modular transform. This choice of a common domain allows vector-valued
integration and differentiation before evaluation in a Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped ContinuousFunctionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem re_mem_axis {z : ℂ} (hz : z ∈ spectrum ℂ (transform S)) : z.re ∈ Axis := by
  rw [← (transform_selfAdjoint S).spectrumRestricts.algebraMap_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact spectrum_transform S hs

/-- Real coordinate of a point of the complex spectrum. -/
def specPoint : C(spectrum ℂ (transform S), Axis) :=
  ⟨fun z => ⟨z.val.re, re_mem_axis S z.property⟩,
    (Complex.continuous_re.comp continuous_subtypeVal).subtype_mk _⟩

/-- Continuous functional calculus with a complex-valued function of the
real parameter s in [0,1]. -/
def lift : C(Axis, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (cfcHom (R := ℂ) (transform_selfAdjoint S).isStarNormal).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ (specPoint S))

theorem continuous_lift : Continuous (lift S) :=
  (cfcHom_continuous _).comp (ContinuousMap.continuous_precomp _)

/-- Real functions have exactly the existing real calculus. -/
theorem lift_real {f : C(Axis, ℂ)} {g : ℝ → ℝ} (hg : ContinuousOn g Axis)
    (he : ∀ s : Axis, f s = (g s.val : ℂ)) : lift S f = cfc g (transform S) := by
  have hc : ContinuousOn (fun z : ℂ => (g z.re : ℂ)) (spectrum ℂ (transform S)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hg.comp Complex.continuous_re.continuousOn fun _ hz => re_mem_axis S hz)
  rw [cfc_real_eq_complex _ (transform_selfAdjoint S),
    cfc_apply _ _ (transform_selfAdjoint S).isStarNormal hc]
  exact congrArg (cfcHom (R := ℂ) (transform_selfAdjoint S).isStarNormal)
    (ContinuousMap.ext fun z => he (specPoint S z))

/-- As a continuous complex-linear map, for norm derivatives and integrals. -/
def liftLinear : C(Axis, ℂ) →L[ℂ] (E →L[ℂ] E) :=
  ⟨(lift S).toAlgHom.toLinearMap, continuous_lift S⟩

end UniqueCFT.Modular
end
