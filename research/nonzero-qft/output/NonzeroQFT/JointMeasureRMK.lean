module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Cone.Extension

/-! Measure representation of positive real Schwartz distributions. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open MeasureTheory
open scoped CompactlySupported ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def smoothCompactSubmodule : Submodule ℝ C_c(E, ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : E → ℝ)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, CompactlySupportedContinuousMap.coe_zero]
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact ContDiff.add hf hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (c • (f : E → ℝ))
    exact ContDiff.const_smul c hf

private def smoothCompactToSchwartz :
    smoothCompactSubmodule (E := E) →ₗ[ℝ] SchwartzMap E ℝ where
  toFun f := f.val.hasCompactSupport.toSchwartzMap (by
    simpa [smoothCompactSubmodule] using f.property)
  map_add' f g := SchwartzMap.ext fun x => rfl
  map_smul' c f := SchwartzMap.ext fun x => rfl

private theorem exists_smoothCompact_add_nonneg [FiniteDimensional ℝ E] (f : C_c(E, ℝ)) :
    ∃ g : smoothCompactSubmodule (E := E), 0 ≤ g.val + f := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let b : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let B : C_c(E, ℝ) := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
  refine ⟨⟨max C 0 • B, ?_⟩, ?_⟩
  · have hbs : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
    simpa [smoothCompactSubmodule, B, CompactlySupportedContinuousMap.coe_smul, Pi.smul_def] using
      hbs.const_smul (max C 0)
  change ∀ x : E, 0 ≤ max C 0 * b x + f x
  intro x
  by_cases hx : x ∈ tsupport (f : E → ℝ)
  · have hball : x ∈ Metric.closedBall (0 : E) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR x hx).trans (le_max_left _ _)
    rw [b.one_of_mem_closedBall hball, mul_one]
    have habs : |f x| ≤ max C 0 := (Real.norm_eq_abs (f x) ▸ hC x).trans (le_max_left _ _)
    linarith [neg_le_abs (f x)]
  · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]
    exact mul_nonneg (le_max_right _ _) b.nonneg

/-- A positive real linear functional on Schwartz functions is represented on compactly
supported tests by a regular Borel measure. -/
theorem exists_regularMeasure_of_nonneg_schwartz [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : SchwartzMap E ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ (f : SchwartzMap E ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure E, μ.Regular ∧ ∀ (f : SchwartzMap E ℝ),
      HasCompactSupport (f : E → ℝ) → Integrable (f : E → ℝ) μ ∧ L f = ∫ x, f x ∂μ := by
  let p : C_c(E, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨smoothCompactSubmodule, L.comp smoothCompactToSchwartz⟩
  let s : PointedCone ℝ C_c(E, ℝ) :=
    { carrier := {f | 0 ≤ f}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        change 0 ≤ f + g
        exact add_nonneg hf hg
      smul_mem' := by
        rintro ⟨c, hc⟩ f hf
        change ∀ x : E, 0 ≤ c * f x
        exact fun x => mul_nonneg hc (hf x) }
  have hp : ∀ f : p.domain, (f : C_c(E, ℝ)) ∈ s → 0 ≤ p f := by
    intro f hf
    change ∀ x : E, 0 ≤ f.val x at hf
    exact hL (smoothCompactToSchwartz f) hf
  have hmajorant (f : C_c(E, ℝ)) : ∃ g : p.domain, g.val + f ∈ s := by
    change ∃ g : smoothCompactSubmodule (E := E), 0 ≤ g.val + f
    exact exists_smoothCompact_add_nonneg f
  obtain ⟨F, hF, hFpos⟩ := riesz_extension s p hp hmajorant
  let Λ := PositiveLinearMap.mk₀ F (fun f hf => hFpos f (by change 0 ≤ f; exact hf))
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf => ?_⟩
  let g : C_c(E, ℝ) := ⟨⟨f, f.continuous⟩, hf⟩
  let gs : p.domain := ⟨g, by change ContDiff ℝ ∞ (f : E → ℝ); exact f.smooth'⟩
  have hg : smoothCompactToSchwartz gs = f := SchwartzMap.ext fun x => rfl
  refine ⟨g.integrable, ?_⟩
  calc
    L f = p gs := by change L f = L (smoothCompactToSchwartz gs); rw [hg]
    _ = Λ g := (hF gs).symm
    _ = ∫ x, f x ∂(RealRMK.rieszMeasure Λ) := (RealRMK.integral_rieszMeasure Λ g).symm

end NonzeroQFT
end
