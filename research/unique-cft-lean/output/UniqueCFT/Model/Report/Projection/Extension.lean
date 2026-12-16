module

public import UniqueCFT.Conformal.Radial.Functional
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! A bounded insertion may be represented by an everywhere bounded
function of the local record. An identity tested on these insertions
then extends to the full local L² space by continuity on the window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {μ : FieldLaw} {U : Set (Point 2)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_bounded_local {x : Ambient μ} (hx : x ∈ localSpace μ U)
    (hb : ∃ B : ℝ, ∀ᵐ X ∂μ.toMeasure, |x X| ≤ B) :
    ∃ f : TemperedField → ℝ, Measurable[localField U] f ∧
      (∃ B : ℝ, ∀ X, |f X| ≤ B) ∧ ⇑x =ᵐ[μ.toMeasure] f := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨ω,hω⟩ := hB.exists
  have hp := (abs_nonneg _).trans hω
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  let f := fun X => min B (max (-B) (g X))
  refine ⟨f,measurable_const.min (measurable_const.max hg.measurable),⟨B,fun _ =>
    abs_le.mpr ⟨le_min (neg_le_self hp) (le_max_left _ _),min_le_left _ _⟩⟩,?_⟩
  filter_upwards [hB,he] with X hx he'
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  simp only [f,← he',max_eq_right h₁,min_eq_right h₂]

theorem local_identity_of_bounded (T S : Ambient μ →L[ℝ] F)
    (h : ∀ x ∈ localSpace μ U, (∃ B : ℝ, ∀ᵐ X ∂μ.toMeasure, |x X| ≤ B) →
      T x = S x) (x : Ambient μ) (hx : x ∈ localSpace μ U) : T x = S x := by
  refine Lp.induction_stronglyMeasurable (localField_le U) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    (fun u => T u = S u) ?_ ?_ ?_ x (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  · intro b s hs hμ
    let w := indicatorConstLp 2 (localField_le U s hs) hμ.ne b
    refine h w (mem_lpMeas_indicatorConstLp (localField_le U) hs hμ.ne) ⟨|b|,?_⟩
    have he : w =ᵐ[μ.toMeasure] s.indicator (fun _ => b) := indicatorConstLp_coeFn
    filter_upwards [he] with X hX
    rw [hX]
    by_cases hm : X ∈ s <;> simp [hm]
  · intro _ _ _ _ _ _ _ hu hv
    rw [map_add,map_add,hu,hv]
  · exact (isClosed_eq T.continuous S.continuous).preimage continuous_subtypeVal

theorem project_of_bounded (Φ : Ambient μ → F)
    (hb : ∀ R : ℝ, ∃ T : Ambient μ →L[ℝ] F, ∀ x ∈ localSpace μ (inside R), Φ x = T x)
    (c : Point 2) (r : ℝ)
    (h : ∀ x ∈ localSpace μ (insideAt c r), (∃ B : ℝ, ∀ᵐ X ∂μ.toMeasure, |x X| ≤ B) →
      Φ x = Φ ((sphereAt μ c r).starProjection x))
    (x : Ambient μ) (hx : x ∈ localSpace μ (insideAt c r)) :
    Φ x = Φ ((sphereAt μ c r).starProjection x) := by
  obtain ⟨T,hT⟩ := hb (r + radius c)
  let P := (sphereAt μ c r).starProjection
  have hu := localSpace_mono μ (insideAt_contained c r)
  have hv (y : Ambient μ) : P y ∈ localSpace μ (insideAt c r) :=
    sphereAt_inside _ _ _ ((sphereAt μ c r).starProjection_apply_mem _)
  rw [hT _ (hu hx),hT _ (hu (hv x))]
  refine local_identity_of_bounded T (T.comp P) ?_ x hx
  intro y hy hh
  exact (hT _ (hu hy)).symm.trans ((h y hy hh).trans (hT _ (hu (hv y))))

end UniqueCFT.Radial
end
