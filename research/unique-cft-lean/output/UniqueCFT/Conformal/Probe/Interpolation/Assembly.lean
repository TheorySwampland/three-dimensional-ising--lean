module

public import UniqueCFT.Conformal.Probe.Interpolation.Estimate
public import UniqueCFT.Conformal.Probe.Uniform
import Mathlib.Tactic.Positivity

/-! A patch estimate from spatial bounds on the kernels in the
target coordinates. The same patch and constants work in every order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.Patch

open Set MeasureTheory MeasureTheory.Measure Observation.Collision Filter Topology

variable {I ι : Type*} [Fintype I] [DecidableEq I]
  {Y Ω : ι → Type*} [∀ i, MeasurableSpace (Y i)] [∀ i, Fintype (Ω i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  {D U : Set (I → ℝ)} {f g : (I → ℝ) → (I → ℝ)}
  {A B : (I → ℝ) → (I → ℝ) →L[ℝ] (I → ℝ)}
  {H E C c K : ℝ} {l : Filter ι} {h : ι → ℝ} {s : Regime}
  (μ : Measure (I → ℝ)) [IsAddHaarMeasure μ]
  {ρ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {p : ∀ i, Y i → Ω i → ℝ} {ξ : ∀ i, Ω i → (I → ℝ) → ℝ}
  (P : Patch D U f g A B H)

include P

theorem estimates (hp : ∀ᶠ i in l, 0 < h i) (hh : Tendsto h l (𝓝 0))
    (mp : ∀ i j, Measurable fun y => p i y j)
    (hpos : ∀ i y j, 0 ≤ p i y j) (hone : ∀ i y, ∑ j, p i y j = 1)
    (mξ : ∀ᶠ i in l, ∀ j, Measurable (ξ i j))
    (hc : 0 < c) (hK : 1 ≤ K) (hC : labelConstant K c ≤ C)
    (hw : ∀ᶠ i in l, Window (ρ i) (p i) (ξ i) s.γ c K (μ.restrict (f '' U)) s.l)
    (hs : ∀ n, SmallTails l ρ (μ.restrict (f '' U)) (f '' U)
      (fun i => kernel (p i) (ξ i) n))
    (hl : ∀ n, ∀ᶠ i in l, ∀ y, LocallyIntegrable (kernel (p i) (ξ i) n y) (locations μ n))
    (hm : ∀ n, ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ y,
      KernelModulus (f '' U) r M (h i) (kernel (p i) (ξ i) n y))
    (hb : ∀ n, ∀ r : ℝ, 0 < r → ∀ᶠ i in l, Budget (ρ i)
      ((locations μ n).restrict (region (f '' U) n r))
      (h i) (axes axis) (rates (velocity U f g)) (kernel (p i) (ξ i) n)
      (derivativeCost s (Fintype.card I) E C n)) :
    KernelEstimates l ρ p ξ μ (μ.restrict (f '' U)) U h axis (line f g) (velocity U f g)
      s E ((2 : ℝ) ^ Module.finrank ℝ (I → ℝ)) C c K := by
  refine ⟨hp, hh, axis_norm_le, P.inner.measurable_speed P.edge, mξ, by positivity,
    hc, hK, hC, fun n _ ht => P.endpoint μ ht n, hw, ?_⟩
  intro n
  refine P.interior_estimate μ hp hh ?_ (hs n) (hl n) (hm n) (hb n)
  filter_upwards [mξ, hw] with i hmi hwi
  exact kernel_memLp (mp i) (hpos i) (hone i) hmi hwi n

end UniqueCFT.Probe.Patch
end
