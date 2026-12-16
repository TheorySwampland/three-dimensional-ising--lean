module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import OSReconstruction.SCV.HeadFiberFubini
import OSReconstruction.SCV.SchwartzExternalProduct

/-! Restricting a tempered distribution to an orbit of Schwartz translations.
A shear makes the time smearing a Schwartz function on the full product.
The scalar Fubini theorem is then available for every continuous functional. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open MeasureTheory
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def shear (a : E) : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, p.2 - p.1 • a)
      invFun := fun p => (p.1, p.2 + p.1 • a)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun t p => by simp [smul_sub, smul_smul] }

/-- Smear a vector of Schwartz tests along an arbitrary real line. -/
theorem exists_smear (a : E) (f : 𝓢(ℝ, ℂ)) (g : 𝓢(E, ℂ)) :
    ∃ v : 𝓢(E, ℂ), ∀ w : 𝓢(E, ℂ) →L[ℂ] ℂ,
      w v = ∫ t : ℝ, f t * w (SchwartzMap.compSubConstCLM ℂ (t • a) g) := by
  let n := Module.finrank ℝ E
  let b : E ≃L[ℝ] (Fin n → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let e : (ℝ × E) ≃L[ℝ] (Fin (n+1) → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr b).trans
      (Fin.consEquivL ℝ (fun _ : Fin (n+1) => ℝ))
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e.symm.trans (shear a))
    (SCV.schwartzExternalProduct f g)
  let P : 𝓢(Fin n → ℝ, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ b
  refine ⟨P (SCV.sliceIntegralCLM n F), fun w => ?_⟩
  rw [← ContinuousLinearMap.comp_apply, SCV.continuousLinearMap_apply_sliceIntegralCLM_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he : P (SCV.schwartzPartialEval₁ (SCV.headTailProductSchwartzCLM n F) t) =
      f t • SchwartzMap.compSubConstCLM ℂ (t • a) g := by
    apply SchwartzMap.ext
    intro x
    have hx : e.symm (Fin.cons t (b x)) = (t,x) := e.symm_apply_apply (t,x)
    simp only [P, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SCV.schwartzPartialEval₁_apply, SCV.headTailProductSchwartzCLM_apply, F,
      ContinuousLinearEquiv.trans_apply, hx]
    rfl
  simp only [ContinuousLinearMap.comp_apply, he, map_smul, smul_eq_mul]

end UniqueCFT.GNS.Spectrum
end
