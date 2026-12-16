module

public import UniqueCFT.Lattice.Observation.HitAverage
public import UniqueCFT.Observation.Erasure.Shift
import Mathlib.Tactic.Ring

/-! Single-site hits under the actual observation law. The input
configuration space may differ from the two pinned model spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

variable {B ι E : Type*} [MeasurableSpace B] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Graph V L) {H : B → V → ℝ} (mH : ∀ i, Measurable fun b => H b i)
    (x : V) (r : ι → V) {w : ι → E} (hw : Signal.Orthogonal w)
    {v c C K p : ℝ}

include hw in
/-- Fixed-shift projection estimate for one initial field. -/
theorem sum_sq_hit_shift {h : V → ℝ} {S T : Finset V} (hx : x ∈ S) (hr : ∀ i, r i ∈ T)
    (hC : 0 < C) (hcross : Mixing.CrossRatioBound (Mixing.blockWeight (coupling G) h S T) C)
    (a : E) :
    (∑ i, ‖w i‖ ^ 2 *
      (∫ y, opposite (coupling G) (h + Gibbs.field r w (y + a)) x (hit G x {r i})
          ∂stdGaussian E) ^ 2) ≤ (Real.log C) ^ 2 / 4 := by
  have hb := hw.sum_sq_integral_meanGap_le
    (pinnedLaw (coupling G) h x true) (pinnedLaw (coupling G) h x false)
    (Gibbs.spin r) (Gibbs.spin r) (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_sum _ _ _ _)
    (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_sum _ _ _ _)
    (pinned_logRatio_le hx hcross hC hr w) a
  simp only [meanGap_eq_hit _ _ _ _ hw, integral_const_mul, mul_pow] at hb
  rw [le_div_iff₀ (by norm_num), Finset.sum_mul]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring)) hb

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {Ω : Type*} [Fintype Ω]

include hw mH in
/-- The same projection cost after mixing over arbitrary input shifts and
the external record. This is the law appearing in the erasure estimate. -/
theorem sum_sq_hit_conditional {S T : Finset V} (hx : x ∈ S) (hr : ∀ i, r i ∈ T)
    (hC : 0 < C)
    (hcross : ∀ᵐ b ∂ρ, Mixing.CrossRatioBound (Mixing.blockWeight
      (coupling G) (H b) S T) C)
    (q : B → Ω → ℝ) (U : Ω → E) (mq : ∀ j, Measurable fun b => q b j)
    (hq : ∀ b j, 0 ≤ q b j) (sq : ∀ b, ∑ j, q b j = 1) :
    let μ := densityMeasure (ρ.prod (stdGaussian E)) (Mixture.conditionalDensity q U)
    (∑ i, ‖w i‖ ^ 2 *
      (∫ z, opposite (coupling G) (updated H r w z) x (hit G x {r i}) ∂μ) ^ 2) ≤
        (Real.log C) ^ 2 / 4 := by
  let A := pinnedExperiment (coupling G) x r w H mH
  let F := fun i => A.full (hit G x {r i})
  have he (i : ι) (z : B × E) :
      F i z = opposite (coupling G) (updated H r w z) x (hit G x {r i}) :=
    pinned_full _ _ mH _ hw _ z
  have hn (i z) : |F i z| ≤ 1 := by
    have h := A.full_nonneg _ (hit_nonneg G x {r i}) z
    exact (abs_of_nonneg h).trans_le (A.full_le_one _ (hit_le_one G x {r i}) z)
  simp only [← he]
  refine sum_sq_conditional_le ρ q U mq hq sq _ F (fun _ => sq_nonneg _)
    (fun _ => A.measurable_full _) hn ?_
  filter_upwards [hcross] with b hb
  intro a
  simp only [he, updated]
  exact sum_sq_hit_shift G x r hw hx hr hC hb a

end UniqueCFT.Erasure
end
