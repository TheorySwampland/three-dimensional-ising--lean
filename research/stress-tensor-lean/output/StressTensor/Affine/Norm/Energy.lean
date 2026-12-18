module

public import StressTensor.Affine.Norm.Fourth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The tensor estimates are measured in the physical exterior law.
A geometric bound on each order suffices for the entire amplified
energy in L² and hence for the local tangent in L⁴. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter MeasureTheory UniqueCFT.Observation
open ProbabilityTheory (stdGaussian)
open Translation (IntegralBound)
open scoped Topology RealInnerProductSpace

variable {Ω I X : Type*} [Fintype Ω] [Fintype I] [MeasurableSpace X]
  (p : Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I)

theorem energy_tendsto (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    Tendsto (fun k => ∑ n ∈ Finset.range k, coefficient n (tangentMoment p S V n))
      atTop (𝓝 (energy p S V)) := by
  obtain ⟨R, _, hR⟩ := tensor_slope_bound p S V hp h1
  have hs : Summable (fun n => coefficient n (tangentMoment p S V n)) := by
    refine Summable.of_norm_bounded
      (NormedSpace.expSeries_div_hasSum_exp (3 * Fintype.card I * R ^ 2)).summable ?_
    intro n
    refine norm_coefficient_le n _ fun t => le_of_tendsto
      (tensor_slope_tendsto p S V n t).abs ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds
      (0 : ℝ) one_pos)] with a ha
    exact hR a (by simpa [Metric.mem_closedBall, Real.dist_eq] using ha) n t
  exact hs.hasSum.tendsto_sum_nat

variable {ρ : Measure X} {q : X → Ω → ℝ} {C : ℝ}

theorem measurable_coefficient (mq : ∀ i, Measurable fun x => q x i) (n : ℕ) :
    Measurable (fun x => coefficient n (tangentMoment (q x) S V n)) := by
  refine (measurable_const.mul (Finset.measurable_fun_sum _ fun t _ =>
    Measurable.pow_const ?_ 2)).div_const _
  exact Finset.measurable_fun_sum _ fun i _ => (mq i).mul_const _

theorem coefficient_l2 (mq : ∀ i, Measurable fun x => q x i)
    (hC : 0 ≤ C) (h : CoefficientBound ρ q S V C) (n : ℕ) :
    L2Bound ρ (fun x => coefficient n (tangentMoment (q x) S V n))
      (C * (1 / 2 : ℝ)^n) := by
  let c : ℝ := 3 ^ n / n.factorial
  have hb := (h n).scale (sq_nonneg c)
  have he (x : X) : coefficient n (tangentMoment (q x) S V n) ^ 2 =
      c ^ 2 * (∑ t : Fin n → I, tangentMoment (q x) S V n t ^ 2) ^ 2 := by
    unfold coefficient c
    ring
  apply L2Bound.of_integral_le ((memLp_two_iff_integrable_sq
    (measurable_coefficient S V mq n).aestronglyMeasurable).mpr ?_) (by positivity)
  · simp_rw [he]
    refine hb.le.trans ?_
    rw [← mul_pow]
    have hc : c * (C * (n.factorial : ℝ) * (1 / 16 : ℝ) ^ n) = C * (3/16 : ℝ)^n := by
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      unfold c
      rw [div_pow, div_pow, one_pow]
      field_simp
    rw [hc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hC) _
  · simp_rw [he]
    exact hb.integrable

private theorem geometric_cost (hC : 0 ≤ C) (k : ℕ) :
    (∑ n ∈ Finset.range k, C * (1 / 2 : ℝ)^n) ≤ 2*C := by
  have h (j : ℕ) :
      (∑ n ∈ Finset.range j, C * (1 / 2 : ℝ)^n) = 2*C - 2*C*(1/2 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem energy_square (mq : ∀ i, Measurable fun x => q x i)
    (hq : ∀ x i, 0 ≤ q x i) (h1 : ∀ x, ∑ i, q x i = 1)
    (hC : 0 ≤ C) (h : CoefficientBound ρ q S V C) :
    IntegralBound ρ (fun x => energy (q x) S V ^ 2) ((2*C)^2) := by
  refine bound_limit (F := fun k x =>
    (∑ n ∈ Finset.range k, coefficient n (tangentMoment (q x) S V n)) ^ 2)
    ?_ (fun _ _ => sq_nonneg _) (fun x => (energy_tendsto _ S V (hq x) (h1 x)).pow 2)
    tendsto_const_nhds (sq_nonneg _)
  intro k
  have hb := (L2Bound.sum (X := fun n x => coefficient n (tangentMoment (q x) S V n))
    (e := fun n => C * (1/2 : ℝ)^n) (Finset.range k)
    (fun n _ => coefficient_l2 S V mq hC h n)).mono (geometric_cost hC k)
  exact ⟨hb.memLp.integrable_sq, hb.integral_le⟩

theorem measurable_tangent (mq : ∀ i, Measurable fun x => q x i) :
    Measurable (conditionalTangent q S V) := by
  refine Finset.measurable_fun_sum _ fun i _ => ((mq i).comp measurable_fst).mul ?_
  exact ((Gaussian.continuous_kernel (S i)).mul
    (continuous_const.inner (continuous_id.sub continuous_const))).measurable.comp measurable_snd

theorem conditional_fourth [IsProbabilityMeasure ρ]
    (mq : ∀ i, Measurable fun x => q x i) (hq : ∀ x i, 0 ≤ q x i)
    (h1 : ∀ x, ∑ i, q x i = 1) (hC : 0 ≤ C) (h : CoefficientBound ρ q S V C) :
    IntegralBound (ρ.prod (stdGaussian (EuclideanSpace ℝ I)))
      (fun z => conditionalTangent q S V z ^ 4) ((2*C)^2) := by
  have hb := energy_square S V mq hq h1 hC h
  have hf (x : X) := tangent_fourth (q x) S V (hq x) (h1 x)
  have hm : AEStronglyMeasurable (fun z => conditionalTangent q S V z ^ 4)
      (ρ.prod (stdGaussian (EuclideanSpace ℝ I))) :=
    ((measurable_tangent S V mq).pow_const _).aestronglyMeasurable
  have hi : Integrable (fun z => conditionalTangent q S V z ^ 4)
      (ρ.prod (stdGaussian (EuclideanSpace ℝ I))) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall fun x => (hf x).integrable, ?_⟩
    have hnn (z) : 0 ≤ conditionalTangent q S V z ^ 4 := by positivity
    simp only [Real.norm_of_nonneg (hnn _)]
    exact hb.integrable.mono_nonneg hm.integral_prod_right'
      (.of_forall fun _ => integral_nonneg fun _ => by positivity)
      (.of_forall fun x => (hf x).le)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono hi.integral_prod_left hb.integrable (fun x => (hf x).le)).trans hb.le

end StressTensor.Affine.Norm
end
