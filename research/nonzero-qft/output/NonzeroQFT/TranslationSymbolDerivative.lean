module

public import NonzeroQFT.TranslationSymbol
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Holomorphy in the closed subspace of real translation symbols. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Filter Set
open scoped Topology BoundedContinuousFunction

/-- A derivative of a subspace-valued function is still subspace-valued when that
subspace is closed. The difference quotients converge in the inherited norm. -/
theorem differentiableAt_into_closed_submodule
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Submodule ℂ F) (hS : IsClosed (S : Set F))
    {f : E → S} {z : E} (hf : DifferentiableAt ℂ (fun w => (f w : F)) z) :
    DifferentiableAt ℂ f z := by
  obtain ⟨L, hL⟩ := hf
  have hmem (w : E) : L w ∈ S :=
    hS.mem_of_tendsto (hL.hasLineDerivAt w).tendsto_slope_zero
      (Eventually.of_forall fun t => S.smul_mem _ (S.sub_mem (f _).property (f _).property))
  refine ⟨L.codRestrict S hmem, ?_⟩
  have ht := hasFDerivAt_iff_tendsto.mp hL
  exact hasFDerivAt_iff_tendsto.mpr ht

/-- The spectral symbol regarded as an element of the closed span of real translations
where it belongs to that span. -/
def translationSymbolValue (z : Fin 3 → ℂ) : translationSymbolSpan := by
  classical
  exact if h : spectralTubeMultiplier z ∈ translationSymbolSpan then ⟨_, h⟩ else 0

theorem translationSymbolValue_coe {z : Fin 3 → ℂ}
    (hz : spectralTubeMultiplier z ∈ translationSymbolSpan) :
    (translationSymbolValue z : coordinateSpectralCone →ᵇ ℂ) = spectralTubeMultiplier z := by
  simp [translationSymbolValue, hz]

theorem norm_translationSymbolValue_le_one (z : Fin 3 → ℂ) : ‖translationSymbolValue z‖ ≤ 1 := by
  classical
  unfold translationSymbolValue
  split_ifs
  · exact norm_spectralTubeMultiplier_le_one z
  · simp

theorem translationSymbolValue_real (g : RealTranslation) :
    translationSymbolValue (realTranslationPoint g) = ⟨realTranslationSymbol g, realTranslationSymbol_mem g⟩ :=
  Subtype.ext (translationSymbolValue_coe (realTranslationSymbol_mem g))

/-- Lifting the uniform-norm spectral symbol to the closed span preserves its
complex Fréchet differentiability throughout the open tube. -/
theorem differentiableOn_translationSymbolValue_of_mem
    (hmem : ∀ z, 0 < ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateTubeMargin 0 z →
      spectralTubeMultiplier z ∈ translationSymbolSpan) :
    DifferentiableOn ℂ translationSymbolValue
      {z | 0 < ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateTubeMargin 0 z} := by
  intro z hz
  have ho : IsOpen {z | 0 < ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateTubeMargin 0 z} :=
    isOpen_lt continuous_const continuous_spectralTubeMargin
  have hnear := ho.mem_nhds hz
  have heq : (fun w => (translationSymbolValue w : coordinateSpectralCone →ᵇ ℂ)) =ᶠ[𝓝 z]
      spectralTubeMultiplier := by
    filter_upwards [hnear] with w hw
    exact translationSymbolValue_coe (hmem w hw)
  have hd := (differentiableOn_spectralTubeMultiplier z hz).differentiableAt hnear
  exact (differentiableAt_into_closed_submodule translationSymbolSpan (Submodule.isClosed_topologicalClosure _)
    (hd.congr_of_eventuallyEq heq)).differentiableWithinAt

end NonzeroQFT
end
