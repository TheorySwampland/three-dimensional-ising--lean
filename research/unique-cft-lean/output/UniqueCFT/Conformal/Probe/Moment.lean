module

public import UniqueCFT.Conformal.Probe.Amplification
public import UniqueCFT.Conformal.Probe.Experiment
import Mathlib.Tactic.Linarith

/-! Uniform constants for the endpoint and input moments in a local
experiment. The model posterior and the actual input posterior need
not agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory ProbabilityTheory Observation Observation.Mixture Observation.Collision Probe

variable {X B F : Type*} [MeasurableSpace B] [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    {μ ν : Measure X} [IsFiniteMeasure μ] [SigmaFinite ν]
    {g : X → ℝ → X} {t W J C c K a : ℝ} {s : Regime} {u : X → ℝ}

namespace Probe.Pairing

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
    {S : Ω → F}

/-- The same numeric bound applies at the larger amplitude and at both
signs of the requested moment order. -/
theorem moments_of_small_window
    (hs : Pairing μ S S (profile ξ g u t) (profile ξ g u t))
    (mp : ∀ i, Measurable fun b => p b i)
    (hp : ∀ b i, 0 ≤ p b i) (hp1 : ∀ b, ∑ i, p b i = 1)
    (mξ : ∀ i, Measurable (ξ i))
    (hJ : 0 ≤ J) (hc : 0 < c) (hK : 1 ≤ K) (hC : labelConstant K c ≤ C)
    (hw : Window ρ p ξ s.γ c K ν s.l)
    (hg : ∀ n : ℕ, Pullback (locations μ n) (locations ν n)
      (fun x => positions g x t) (J ^ n))
    (hu : ∀ᵐ x ∂μ, |u x| ≤ W) (hm : ∀ i, Measurable (profile ξ g u t i))
    (ha : 1 ≤ a) (hr : amplification a ^ 2 * (W ^ 2 * kernelRatio s J C) ≤ 1 / 2) :
    RpowBound (ρ.prod (stdGaussian F))
      (conditionalDensity p (fun i => amplification a • S i)) 2 2 ∧
    RpowBound (ρ.prod (stdGaussian F)) (conditionalDensity p S) a 2 ∧
    RpowBound (ρ.prod (stdGaussian F)) (conditionalDensity p S) (-a) 2 := by
  have hl := hs.amplified_of_window mp hp hp1 mξ hJ hc hK hC hw hg hu hm
    (hr.trans_lt (by norm_num))
  have hb := hl.mono (L := 2) (by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith)
  exact ⟨hb, conditional_rpowBound_of_amplified ρ p S mp hp hp1 ha hb⟩

end Probe.Pairing

namespace Observation.Mixture.LocalExperiment

variable {E Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [BorelSpace B] [FiniteDimensional ℝ B]
    (e : LocalExperiment E B F Ω Ω') {ξ : Ω' → X → ℝ}

/-- A possibly different experiment gives the same uniform input bound
from its own posterior window, under the actual exterior distribution. -/
theorem input_of_window
    (hs : Pairing μ (interiorSignal e.L e.U) (interiorSignal e.L e.U)
      (profile ξ g u t) (profile ξ g u t))
    (mξ : ∀ i, Measurable (ξ i))
    (hJ : 0 ≤ J) (hc : 0 < c) (hK : 1 ≤ K) (hC : labelConstant K c ≤ C)
    (hw : Window e.outsideLaw (posterior e.q (exterior e.L e.U)) ξ s.γ c K ν s.l)
    (hg : ∀ n : ℕ, Pullback (locations μ n) (locations ν n)
      (fun x => positions g x t) (J ^ n))
    (hu : ∀ᵐ x ∂μ, |u x| ≤ W) (hm : ∀ i, Measurable (profile ξ g u t i))
    (ha : 1 ≤ a) (hr : amplification a ^ 2 * (W ^ 2 * kernelRatio s J C) ≤ 1 / 2) :
    RpowBound e.reference e.input a 2 :=
  (hs.moments_of_small_window (measurable_posterior e.q (exterior e.L e.U))
    (posterior_nonneg _ _ e.hq e.hq1) (sum_posterior _ _ e.hq e.hq1)
    mξ hJ hc hK hC hw hg hu hm ha hr).2.1

end Observation.Mixture.LocalExperiment
end UniqueCFT
end
