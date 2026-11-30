module

public import NonzeroQFT.MirrorBox
public import NonzeroQFT.FreeState

/-! Reflection positivity through native site mirrors of the thermodynamic free state. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

/-- Reflection positivity for complex-valued continuous functions of the spins on
one open side of a native lattice mirror. -/
def LatticeMirror.SpinReflectionPositive (m : LatticeMirror)
    (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ A : SpinConfiguration → ℂ, Continuous A →
    (∀ σ τ, (∀ z : Site, 0 < m.height z → σ z = τ z) → A σ = A τ) →
    let q := ∫ σ, starRingEnd ℂ (A (σ ∘ m.site)) * A σ ∂ν.toMeasure
    q.im = 0 ∧ 0 ≤ q.re

/-- The finite Gibbs reflection inequality, for an arbitrary complex function of the
strictly positive box sites. -/
def LatticeMirror.FreeBoxReflectionPositive (m : LatticeMirror) (β : ℝ) : Prop :=
  ∀ (r : ℕ) (A : BoxConfig r → ℂ),
    (∀ σ τ, (∀ z : ↥(box r), 0 < m.height z.val → σ z = τ z) → A σ = A τ) →
    let q := (∑ σ : BoxConfig r,
      starRingEnd ℂ (A (σ ∘ m.boxSite r)) * A σ * (weight β .free σ : ℂ)) /
        ∑ σ : BoxConfig r, (weight β .free σ : ℂ)
    q.im = 0 ∧ 0 ≤ q.re

private theorem extendBoxConfig_mirror (m : LatticeMirror) {r : ℕ} (σ : BoxConfig r) :
    extendBoxConfig (σ ∘ m.boxSite r) =
      extendBoxConfig σ ∘ m.site := by
  funext x
  by_cases hx : x ∈ box r
  · have hrx := (m.mem_box r x).2 hx
    simp only [extendBoxConfig, dite_eq_left hx, dite_eq_left hrx, Function.comp_apply]
    rfl
  · have hrx := (m.mem_box r x).not.mpr hx
    simp only [extendBoxConfig, dite_eq_right hx, dite_eq_right hrx, Function.comp_apply]

/-- The finite free Gibbs inequalities pass to the continuous positive-time spin
observables in the thermodynamic limit. -/
theorem IsFreeBoundaryState.mirrorSpinReflectionPositive_of_box (m : LatticeMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hfinite : m.FreeBoxReflectionPositive β) : m.SpinReflectionPositive ν := by
  intro A hA hdepends
  let B (σ : SpinConfiguration) : ℂ :=
    starRingEnd ℂ (A (σ ∘ m.site)) * A σ
  have hreflect : Continuous (fun σ : SpinConfiguration => σ ∘ m.site) :=
    continuous_pi fun x => continuous_apply (m.site x)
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
        (h : ∀ z : ↥(box r), 0 < m.height z.val → σ z = τ z) :
        A (extendBoxConfig σ) = A (extendBoxConfig τ) := by
      apply hdepends
      intro x hx
      by_cases hb : x ∈ box r
      · simpa only [extendBoxConfig, dite_eq_left hb] using h ⟨x, hb⟩ hx
      · simp only [extendBoxConfig, dite_eq_right hb]
    have hq := hfinite r (fun σ => A (extendBoxConfig σ)) hdependsBox
    simpa only [integral_freeBoxLaw, B, extendBoxConfig_mirror] using hq
  constructor
  · exact isClosed_singleton.mem_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp hlimit)
      (Eventually.of_forall fun r => (hpos r).1)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlimit)
      (Eventually.of_forall fun r => (hpos r).2)

/-- Any free thermodynamic state satisfies reflection positivity across a native site mirror. -/
theorem IsFreeBoundaryState.mirrorSpinReflectionPositive (m : LatticeMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) :
    m.SpinReflectionPositive ν :=
  hν.mirrorSpinReflectionPositive_of_box m (m.freeBox_reflected_pairing β)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
