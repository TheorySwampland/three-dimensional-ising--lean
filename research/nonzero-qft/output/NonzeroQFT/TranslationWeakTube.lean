module

public import NonzeroQFT.TranslationSymbol
import NonzeroQFT.TranslationWeakHolomorphy
import Mathlib.Analysis.Convex.Topology

/-! The strict-tube multipliers are uniform limits of real translation symbols. -/

public section
noncomputable section
namespace NonzeroQFT

open Complex Filter Set
open scoped Topology BoundedContinuousFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit

private def spectralTubeLine (z : Fin 3 → ℂ) (w : ℂ) : Fin 3 → ℂ :=
  fun i => (z i).re + w * (z i).im

private theorem spectralTubeLine_I (z : Fin 3 → ℂ) : spectralTubeLine z I = z := by
  funext i
  apply Complex.ext <;> simp [spectralTubeLine, Complex.mul_re, Complex.mul_im]

private theorem spectralTubeLine_margin (z : Fin 3 → ℂ) (w : ℂ) :
    coordinateTubeMargin 0 (spectralTubeLine z w) = (z 0).re + (z 0).im * w.re -
      (|(z 1).im| + |(z 2).im|) * |w.im| := by
  simp only [coordinateTubeMargin_zero, spectralTubeLine, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    mul_zero, zero_add, sub_zero, abs_mul]
  ring

private theorem convex_spectralTubeLine (z : Fin 3 → ℂ) :
    Convex ℝ {w | 0 < coordinateTubeMargin 0 (spectralTubeLine z w)} := by
  let A := |(z 1).im| + |(z 2).im|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let left : ℂ →ₗ[ℝ] ℝ := A • Complex.imCLM.toLinearMap - (z 0).im • Complex.reCLM.toLinearMap
  let right : ℂ →ₗ[ℝ] ℝ := -A • Complex.imCLM.toLinearMap - (z 0).im • Complex.reCLM.toLinearMap
  have hset : {w | 0 < coordinateTubeMargin 0 (spectralTubeLine z w)} =
      {w | left w < (z 0).re} ∩ {w | right w < (z 0).re} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, spectralTubeLine_margin, left, right,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
      Complex.imCLM_apply, Complex.reCLM_apply]
    change 0 < (z 0).re + (z 0).im * w.re - A * |w.im| ↔ _
    have habs : A * |w.im| = |A * w.im| := by rw [abs_mul, abs_of_nonneg hA]
    rw [habs]
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := abs_lt.mp (sub_pos.mp h)
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      apply sub_pos.mpr
      apply abs_lt.mpr
      constructor <;> linarith
  rw [hset]
  exact (convex_halfSpace_lt left.isLinear _).inter (convex_halfSpace_lt right.isLinear _)

private theorem spectralTubeLine_ofReal_mem (z : Fin 3 → ℂ) (t : ℝ)
    (ht : 0 < coordinateTubeMargin 0 (spectralTubeLine z (t : ℂ))) :
    spectralTubeMultiplier (spectralTubeLine z (t : ℂ)) ∈ translationSymbolSpan := by
  have ht₀ : 0 ≤ (z 0).re + t * (z 0).im := by
    simpa [spectralTubeLine_margin, mul_comm] using ht.le
  let g : RealTranslation := (⟨(z 0).re + t * (z 0).im, ht₀⟩,
    WithLp.toLp 2 ![(z 1).re + t * (z 1).im, (z 2).re + t * (z 2).im])
  have hg : realTranslationPoint g = spectralTubeLine z (t : ℂ) := by
    funext i
    fin_cases i <;> simp [g, realTranslationPoint, spectralTubeLine]
    change (((z 0).re + t * (z 0).im : ℝ) : ℂ) = ((z 0).re : ℂ) + (t : ℂ) * (z 0).im
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [← hg]
  exact realTranslationSymbol_mem g

/-- Each interior complex multiplier belongs to the closed span of real translation
characters. Membership extends from a real interval along the complex line through
the real part of the displacement. -/
theorem spectralTubeMultiplier_mem_closedSpan {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    spectralTubeMultiplier z ∈ translationSymbolSpan := by
  let U : Set ℂ := {w | 0 < coordinateTubeMargin 0 (spectralTubeLine z w)}
  have hline : Differentiable ℂ (spectralTubeLine z) := by
    unfold spectralTubeLine
    fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_spectralTubeMargin.comp hline.continuous)
  have hU₀ : (0 : ℂ) ∈ U := by
    have hp : 0 < (z 0).re := by
      rw [coordinateTubeMargin_zero] at hz
      linarith [abs_nonneg (z 1).im, abs_nonneg (z 2).im]
    simpa [U, spectralTubeLine_margin] using hp
  have hUI : I ∈ U := by simpa [U, spectralTubeLine_I] using hz
  have hf : DifferentiableOn ℂ (spectralTubeMultiplier ∘ spectralTubeLine z) U :=
    differentiableOn_spectralTubeMultiplier.comp hline.differentiableOn fun _ h => h
  have he : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (t : ℂ) ∈ U := by
    have hmem : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), w ∈ U := hU.mem_nhds hU₀
    exact ((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (by simpa only [ofReal_zero] using hmem)
  have hreal : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (spectralTubeMultiplier ∘ spectralTubeLine z) (t : ℂ) ∈ translationSymbolSpan :=
    (he.mono fun t ht => spectralTubeLine_ofReal_mem z t ht).frequently
  have hclosed : IsClosed (translationSymbolSpan : Set (coordinateSpectralCone →ᵇ ℂ)) :=
    Submodule.isClosed_topologicalClosure _
  have hall := mapsTo_submodule_of_frequently_mem_real translationSymbolSpan hclosed
    (hf.analyticOnNhd hU) (convex_spectralTubeLine z).isPreconnected
    (show ((0 : ℝ) : ℂ) ∈ U by simpa only [ofReal_zero] using hU₀) hreal
  change spectralTubeMultiplier z ∈ (translationSymbolSpan : Set (coordinateSpectralCone →ᵇ ℂ))
  simpa only [Function.comp_apply, spectralTubeLine_I] using hall hUI

end NonzeroQFT
end
