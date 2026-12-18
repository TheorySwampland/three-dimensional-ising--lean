module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A local L² bound suffices for convergence of signed integrals. We
first apply Fatou to the squares and then truncate the discrepancy. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℝ → X → ℝ} {g : X → ℝ} {C : ℝ}

private theorem square_limit (hm : ∀ a, 0 < a → AEStronglyMeasurable (F a) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun a => F a x) (𝓝[>] 0) (𝓝 (g x)))
    (hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (fun x => F a x ^ 2) μ ∧
      (∫ x, F a x ^ 2 ∂μ) ≤ C) :
    AEStronglyMeasurable g μ ∧ Integrable (fun x => g x ^ 2) μ := by
  obtain ⟨a, _, ha, ha0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hv : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall ha⟩
  have hg : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hm _ (ha n))
      (ht.mono fun _ hx => hx.comp hv)
  have hs : AEStronglyMeasurable (fun x => g x ^ 2) μ := (hg.aemeasurable.pow_const 2).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun x => F (a n) x ^ 2) 1 μ ≤ ENNReal.ofReal C := by
    filter_upwards [hv.eventually hb] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm hn.1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hn.1]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hn.2
  have hl := Lp.eLpNorm_le_of_ae_tendsto hbound (fun n => ((hm _ (ha n)).aemeasurable.pow_const 2).aestronglyMeasurable)
    hs (ht.mono fun _ hx => (hx.comp hv).pow 2)
  exact ⟨hg, memLp_one_iff_integrable.mp (hl.trans_lt ENNReal.ofReal_lt_top)⟩

private theorem truncation (x y : ℝ) {R : ℝ} (hR : 0 < R) :
    |x - y| ≤ min |x - y| R + (2 / R) * (x ^ 2 + y ^ 2) := by
  rcases le_total |x-y| R with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  refine (le_add_of_nonneg_left hR.le : (2 / R) * (x ^ 2 + y ^ 2) ≤ _).trans' ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  calc
    _ ≤ |x-y| * |x-y| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (x-y)^2 := by rw [← sq, sq_abs]
    _ ≤ _ := by nlinarith [sq_nonneg (x+y)]

/-- Finite support in measure, an eventual L² bound and a.e. convergence
give absolute integrability and convergence of the ordinary integrals. -/
theorem integral_limit (hm : ∀ a, 0 < a → Integrable (F a) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun a => F a x) (𝓝[>] 0) (𝓝 (g x)))
    (hb : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (fun x => F a x ^ 2) μ ∧
      (∫ x, F a x ^ 2 ∂μ) ≤ C)
    {S : Set X} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤)
    (hsupp : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∉ S, F a x = 0) :
    Integrable g μ ∧ Tendsto (fun a => ∫ x, F a x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨hg, hi⟩ := square_limit (fun a ha => (hm a ha).aestronglyMeasurable) ht hb
  have hz : ∀ᵐ x ∂μ, x ∉ S → g x = 0 := ht.mono fun x hx h =>
    tendsto_nhds_unique (hx.congr' (hsupp.mono fun _ hv => hv x h)) tendsto_const_nhds
  have hI (c : ℝ) : Integrable (S.indicator (fun _ => c)) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  have hg' : Integrable g μ := by
    refine (hi.add (hI 1)).mono' hg ?_
    filter_upwards [hz] with x hx
    simp only [Pi.add_apply, Real.norm_eq_abs]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      nlinarith only [sq_nonneg (|g x| - 1), sq_abs (g x)]
    simp [Set.indicator_of_notMem h, hx h]
  refine ⟨hg', Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let D := C + ∫ x, g x ^ 2 ∂μ
  obtain ⟨R, hR⟩ := exists_gt (max (4 * D / ε) 0)
  have hpos := (le_max_right _ _).trans_lt hR
  have hsmall : 2 / R * D < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    linarith only [(div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hR)]
  let b (a : ℝ) (x : X) := min |F a x - g x| R
  have hm' : ∀ᶠ a in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (b a) μ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact ((((hm a ha).sub hg').abs.aemeasurable).min aemeasurable_const).aestronglyMeasurable
  have hb' : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖b a x‖ ≤ S.indicator (fun _ => R) x := by
    filter_upwards [hsupp] with a ha
    filter_upwards [hz] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b a x from le_min (abs_nonneg _) hpos.le)]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      exact min_le_right _ _
    simp only [b, ha x h, hx h, sub_self, abs_zero, min_eq_left hpos.le, Set.indicator_of_notMem h, le_refl]
  have ht' : ∀ᵐ x ∂μ, Tendsto (fun a => b a x) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ht] with x hx
    simpa only [sub_self, abs_zero, min_eq_left hpos.le, b] using
      (hx.sub_const (g x)).abs.min (tendsto_const_nhds (x := R))
  have hlim := tendsto_integral_filter_of_dominated_convergence _ hm' hb' (hI R) ht'
  rw [integral_zero] at hlim
  filter_upwards [self_mem_nhdsWithin, hb, hm', hb',
    hlim.eventually_lt_const (half_pos hε)] with a ha hba hma hbd hlt
  have hi' := (hI R).mono' hma hbd
  rw [Real.dist_eq, ← integral_sub (hm a ha) hg']
  refine abs_integral_le_integral_abs.trans_lt ?_
  have hle := integral_mono ((hm a ha).sub hg').abs
    (hi'.add ((hba.1.add hi).const_mul (2 / R))) (fun x => truncation (F a x) (g x) hpos)
  rw [integral_add' hi' ((hba.1.add hi).const_mul (2 / R)), integral_const_mul,
    integral_add' hba.1 hi] at hle
  have hmD := mul_le_mul_of_nonneg_left (add_le_add_left hba.2 (∫ x, g x ^ 2 ∂μ))
    (by positivity : 0 ≤ 2 / R)
  refine hle.trans_lt ?_
  exact (add_lt_add hlt (hmD.trans_lt hsmall)).trans_eq (add_halves ε)

end StressTensor.Agreement
end
