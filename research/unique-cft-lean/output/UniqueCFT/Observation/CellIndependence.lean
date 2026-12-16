module

public import UniqueCFT.Observation.MaskGaussian
public import Mathlib.Probability.Independence.Basic

/-! Independence by replacing the noise outside a prescribed mask with a
fresh copy. The first reading can use an arbitrary auxiliary noise. The
second test reads only the original noise, outside the mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- Independence can be checked in a measure-preserving representation
of the original coupling. -/
theorem indepFun_of_preserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T μ ν)
    {U F : Ω' → ℝ} (hU : Measurable U) (hF : Measurable F)
    (h : IndepFun (U ∘ T) (F ∘ T) μ) : IndepFun U F ν := by
  rw [← hT.map_eq, indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B ha hb
  rw [Measure.map_apply hT.measurable ((hU ha).inter (hF hb)),
    Measure.map_apply hT.measurable (hU ha), Measure.map_apply hT.measurable (hF hb),
    Set.preimage_inter]
  exact h.measure_inter_preimage_eq_mul _ _ ha hb

namespace StableMask

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMask V S)

/-- An exterior test vector annihilates any change of the noise on S. -/
theorem inner_select_right {v : V} (hv : ∀ᵐ x ∂μ, x ∈ S → v.val x = 0) (a b : V) :
    ⟪v, h.select a b⟫ = ⟪v, b⟫ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, h.select_coe, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv, switchInput_apply h.measurable a.val b.val] with x hx hs
  by_cases hmem : x ∈ S
  · rw [hx hmem, inner_zero_left, inner_zero_left]
  · rw [hs.2 hmem]

/-- Only the noise on the retained part of the mask is read by a second
selection with the same region. -/
theorem select_select (a b c : V) : h.select (h.select a b) c = h.select a c := by
  apply Subtype.ext
  apply Lp.ext
  simp only [h.select_coe]
  filter_upwards [switchInput_apply h.measurable a.val b.val,
    switchInput_apply h.measurable a.val c.val,
    switchInput_apply h.measurable (switchInput S a.val b.val) c.val] with x h₁ h₂ h₃
  by_cases hx : x ∈ S
  · rw [h₃.1 hx, h₁.1 hx, h₂.1 hx]
  · rw [h₃.2 hx, h₂.2 hx]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {Z : Type*} [MeasurableSpace Z] {γ : Measure Z} [IsProbabilityMeasure γ]

/-- Keep the auxiliary noise intact and refresh the unseen part of the
first Gaussian vector without changing the joint distribution. -/
theorem measurePreserving_refresh :
    MeasurePreserving (fun x : (V × Z) × V => (h.select x.1.1 x.2, x.1.2))
      (((stdGaussian V).prod γ).prod (stdGaussian V)) ((stdGaussian V).prod γ) := by
  have hswap : MeasurePreserving (fun x : (V × Z) × V => ((x.1.1, x.2), x.1.2))
      (((stdGaussian V).prod γ).prod (stdGaussian V))
      (((stdGaussian V).prod (stdGaussian V)).prod γ) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc (stdGaussian V) (stdGaussian V) γ)).comp
      (((MeasurePreserving.id (stdGaussian V)).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (stdGaussian V) γ (stdGaussian V)))
  exact (h.measurePreserving_select.prod (MeasurePreserving.id γ)).comp hswap

/-- Conditional independence of two functions at a fixed spin input.
This includes likelihoods reading two noises and a cosine or cosine
increment reading the original noise only. -/
theorem indepFun_select {U : V × Z → ℝ} {F : V → ℝ}
    (hU : Measurable U) (hF : Measurable F)
    (hu : ∀ x y z, U (h.select x y, z) = U (x, z))
    (hf : ∀ x y, F (h.select x y) = F y) :
    IndepFun U (fun x => F x.1) ((stdGaussian V).prod γ) := by
  apply indepFun_of_preserving h.measurePreserving_refresh hU (hF.comp measurable_fst)
  simp only [Function.comp_def, hu, hf]
  exact indepFun_prod hU hF

end StableMask
end UniqueCFT.Observation
end
