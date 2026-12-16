module

public import UniqueCFT.Lattice.Observation.CellSignal
public import UniqueCFT.Lattice.Even.Cell

/-! Removing the test in a ball produces a bounded measurable weight.
The sampled Ising readout at this weight has the required second moment
for any sufficiently fine sampler, even on a non-monotone subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Δ u R B : ℝ} {c : Point 2} {f : Point 2 → ℝ}

/-- Retain only the part of a test outside a ball. -/
def outsideTest (f : Point 2 → ℝ) (c : Point 2) (u : ℝ) : Point 2 → ℝ :=
  (Metric.closedBall c u)ᶜ.indicator f

theorem readout_sub_outside (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (P : Grid a) (R : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (c : Point 2) (u : ℝ) (σ : SpinConfiguration) :
    readout ν p P R f σ - readout ν p P R (outsideTest f c u) σ =
      readout ν p P R ((Metric.closedBall c u).indicator f) σ := by
  let g := fun x => f x * spinValue σ (P.site x)
  have hi : Integrable g (localVolume R) := by
    have hm : Measurable g :=
      hf.mul (spin_measurable.comp (measurable_const.prodMk P.measurable))
    refine (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, show g x = _ from rfl, abs_mul, abs_spin, mul_one]
    exact hb x
  have he (S : Set (Point 2)) :
      (fun x => S.indicator f x * spinValue σ (P.site x)) = S.indicator g := by
    funext x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  unfold readout outsideTest
  rw [← mul_sub, he, he, integral_indicator measurableSet_closedBall.compl,
    integral_indicator measurableSet_closedBall]
  exact congrArg ((normalization ν p a)⁻¹ * ·)
    (sub_eq_of_eq_add (integral_add_compl measurableSet_closedBall hi).symm)

/-- A ball-restricted linear spin observable has upper limiting L² norm
of order u^(3−Δ), with a constant independent of the ball. -/
theorem limL2_readout_ball {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hR : 0 < R) (hu : 0 < u)
    (P : ∀ n, Grid (mesh n)) (hm : Tendsto m l atTop) (w : Weights f)
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, f x ≠ 0 → x ∈ Metric.closedBall c u) :
    LimL2Bound l (fun _ => ν.val.toMeasure)
      (fun i => readout ν p (P (m i)) R (w.weight (m i))) (signalCost K Δ B * u ^ (3 - Δ)) := by
  have ht := (tendsto_readout_mul (ν := ν) hμ hK hR P P w w).comp hm
  have hb' := limitPair_ball_le (ν := ν) hμ hs hK hlo hhi hu hb hc R
  intro A hA
  have hn : 0 ≤ signalCost K Δ B * u ^ (3 - Δ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu.le _)
  have hA' := hn.trans_lt hA
  filter_upwards [ht.eventually_le_const (hb'.trans_lt (pow_lt_pow_left₀ hA hn (by decide : 2 ≠ 0)))]
    with i hi
  apply L2Bound.of_integral_le _ hA'.le
  · simpa only [Function.comp_apply, sq] using hi
  · apply (memLp_two_iff_integrable_sq
      (measurable_readout ν p _ R (w.measurable _)).aestronglyMeasurable).mpr
    simpa only [sq] using integrable_readout_mul ν p (P (m i)) (P (m i)) R
      (w.measurable (m i)) (w.measurable (m i)) (w.bounded _) (w.bounded _)

/-- The concrete difference used in the core tables. In particular f may
be a compact smooth test, while the indicator at the truncation is sharp. -/
theorem limL2_readout_sub_outside {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hR : 0 < R) (hu : 0 < u)
    (P : ∀ n, Grid (mesh n)) (hm : Tendsto m l atTop)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (c : Point 2) :
    LimL2Bound l (fun _ => ν.val.toMeasure)
      (fun i σ => readout ν p (P (m i)) R f σ -
        readout ν p (P (m i)) R (outsideTest f c u) σ) (signalCost K Δ B * u ^ (3 - Δ)) := by
  let g := (Metric.closedBall c u).indicator f
  have hg (x) : |g x| ≤ B := by
    by_cases h : x ∈ Metric.closedBall c u
    · simpa only [g, Set.indicator_of_mem h] using hb x
    · rw [show g x = 0 from Set.indicator_of_notMem h f, abs_zero]
      exact (abs_nonneg _).trans (hb x)
  let w : Weights g := ⟨fun _ => g, B, fun _ => hf.indicator measurableSet_closedBall,
    fun _ => hg, fun _ => tendsto_const_nhds⟩
  refine (limL2_readout_ball (ν := ν) hμ hs hK hlo hhi hR hu P hm w hg
    (c := c) (fun x hx => by_contra fun h => hx (Set.indicator_of_notMem h f))).congr ?_
  exact .of_forall fun _ => .of_forall fun σ => (readout_sub_outside ν p _ R hf hb c u σ).symm

end UniqueCFT.Observation
end
