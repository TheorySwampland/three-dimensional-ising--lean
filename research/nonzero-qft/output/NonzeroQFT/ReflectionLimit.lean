module

public import NonzeroQFT.FreeState
public import NonzeroQFT.ReflectionSplit

/-! The free-boundary thermodynamic limit preserves spin reflection positivity. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The positive-time reflection inequality for the finite free Gibbs expectation. -/
def FreeBoxSpinReflectionPositive (β : ℝ) : Prop :=
  ∀ (r : ℕ) (A : BoxConfig r → ℂ),
    (∀ σ τ, (∀ z : ↥(box r), 0 < z.val 0 → σ z = τ z) → A σ = A τ) →
    let q := (∑ σ : BoxConfig r,
      starRingEnd ℂ (A (σ ∘ reflectionBoxSite r)) * A σ * (weight β .free σ : ℂ)) /
        ∑ σ : BoxConfig r, (weight β .free σ : ℂ)
    q.im = 0 ∧ 0 ≤ q.re

private theorem extendBoxConfig_reflect {r : ℕ} (σ : BoxConfig r) :
    extendBoxConfig (σ ∘ reflectionBoxSite r) =
      extendBoxConfig σ ∘ latticeTimeReflection := by
  funext x
  by_cases hx : x ∈ box r
  · have hrx := (reflection_mem_box_iff r x).2 hx
    simp only [extendBoxConfig, dite_eq_left hx, dite_eq_left hrx, Function.comp_apply]
    rfl
  · have hrx := (reflection_mem_box_iff r x).not.mpr hx
    simp only [extendBoxConfig, dite_eq_right hx, dite_eq_right hrx, Function.comp_apply]

/-- The finite free Gibbs inequalities pass to the continuous positive-time spin
observables in the thermodynamic limit. -/
theorem IsFreeBoundaryState.latticeSpinReflectionPositive {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hfinite : FreeBoxSpinReflectionPositive β) :
    LatticeSpinReflectionPositive ν := by
  intro A hA hdepends
  let B (σ : SpinConfiguration) : ℂ :=
    starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ
  have hreflect : Continuous (fun σ : SpinConfiguration => σ ∘ latticeTimeReflection) :=
    continuous_pi fun x => continuous_apply (latticeTimeReflection x)
  have hB : Continuous B :=
    (Complex.continuous_conj.comp (hA.comp hreflect)).mul hA
  let F : C(SpinConfiguration, ℂ) := ⟨B, hB⟩
  have hlimit :
      Tendsto (fun r => ∫ σ, B σ ∂(freeBoxLaw β r).toMeasure) atTop
        (𝓝 (∫ σ, B σ ∂ν.toMeasure)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hν.tendsto_freeBoxLaw (BoundedContinuousFunction.mkOfCompact F)
  have hpos (r : ℕ) :
      (∫ σ, B σ ∂(freeBoxLaw β r).toMeasure).im = 0 ∧
        0 ≤ (∫ σ, B σ ∂(freeBoxLaw β r).toMeasure).re := by
    have hdependsBox (σ τ : BoxConfig r)
        (h : ∀ z : ↥(box r), 0 < z.val 0 → σ z = τ z) :
        A (extendBoxConfig σ) = A (extendBoxConfig τ) := by
      apply hdepends
      intro x hx
      by_cases hb : x ∈ box r
      · simpa only [extendBoxConfig, dite_eq_left hb] using h ⟨x, hb⟩ hx
      · simp only [extendBoxConfig, dite_eq_right hb]
    have hq := hfinite r (fun σ => A (extendBoxConfig σ)) hdependsBox
    simpa only [integral_freeBoxLaw, B, extendBoxConfig_reflect] using hq
  constructor
  · exact isClosed_singleton.mem_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp hlimit)
      (Eventually.of_forall fun r => (hpos r).1)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlimit)
      (Eventually.of_forall fun r => (hpos r).2)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
