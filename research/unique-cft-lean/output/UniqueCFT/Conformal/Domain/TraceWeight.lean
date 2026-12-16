module

public import UniqueCFT.Conformal.Domain.PlaneTrace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A common one-sided positive mollifier. A pair of independent
mollifier widths may tend to zero at unrelated rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile

open MeasureTheory Filter Set
open scoped Topology ContDiff

def bump (n : ℕ) : ContDiffBump (HeatField.scale n / 2) :=
  ⟨HeatField.scale n / 8, HeatField.scale n / 4,
    by have h := (HeatField.scale_mem n).1; positivity,
    by linarith [(HeatField.scale_mem n).1]⟩

def standard : Profile where
  ρ n := (bump n).normed volume
  smooth _ := ContDiffBump.contDiff_normed _
  compact _ := ContDiffBump.hasCompactSupport_normed _
  nonneg _ := ContDiffBump.nonneg_normed _
  mass _ := ContDiffBump.integral_normed _
  support n := by
    intro t ht
    rw [ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    change -(HeatField.scale n / 4) ≤ t - HeatField.scale n / 2 ∧
      t - HeatField.scale n / 2 ≤ HeatField.scale n / 4 at ht
    constructor <;> linarith [ht.1, ht.2, (HeatField.scale_mem n).1]

variable (P : Profile) (i : ℕ × ℕ)

def weight (u : ℝ × ℝ) := P.ρ i.1 u.1 * P.ρ i.2 u.2

theorem continuous_weight : Continuous (P.weight i) :=
  ((P.smooth _).continuous.comp continuous_fst).mul
    ((P.smooth _).continuous.comp continuous_snd)

theorem integrable_weight : Integrable (P.weight i) :=
  ((P.smooth _).continuous.integrable_of_hasCompactSupport (P.compact i.1)).mul_prod
    ((P.smooth _).continuous.integrable_of_hasCompactSupport (P.compact i.2))

theorem nonneg_weight (u : ℝ × ℝ) : 0 ≤ P.weight i u :=
  mul_nonneg (P.nonneg _ _) (P.nonneg _ _)

theorem mass_weight : ∫ u : ℝ × ℝ, P.weight i u = 1 := by
  unfold weight
  rw [Measure.volume_eq_prod, integral_prod_mul, P.mass, P.mass, one_mul]

theorem bound_weight {G : ℝ × ℝ → ℝ} {K : ℝ}
    (hb : ∀ u, P.weight i u ≠ 0 → |G u| ≤ K) :
    |∫ u, P.weight i u * G u| ≤ K := by
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((P.integrable_weight i).mul_const K) (Eventually.of_forall fun u => ?_)).trans_eq ?_)
  · change |P.weight i u * G u| ≤ P.weight i u * K
    by_cases hu : P.weight i u = 0
    · simp [hu]
    rw [abs_mul, abs_of_nonneg (P.nonneg_weight i u)]
    exact mul_le_mul_of_nonneg_left (hb u hu) (P.nonneg_weight i u)
  · rw [integral_mul_const, P.mass_weight, one_mul]

theorem average {G : ℝ × ℝ → ℝ} (hg : Continuous G) {K : ℝ} (hb : ∀ u, |G u| ≤ K) :
    Tendsto (fun j => ∫ u, P.weight j u * G u) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) _ (half_pos hε)
  rw [← prod_atTop_atTop_eq]
  have h₁ := HeatField.scale_tendsto.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h₂ := HeatField.scale_tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  filter_upwards [h₁.eventually_lt_const hδ,h₂.eventually_lt_const hδ] with j hj hk
  have hi : Integrable (fun u => P.weight j u * G u) := by
    refine ((P.integrable_weight j).mul_const K).mono'
      ((P.continuous_weight j).mul hg).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg_weight j u)]
    exact mul_le_mul_of_nonneg_left (hb u) (P.nonneg_weight j u)
  have heq : (∫ u, P.weight j u * G u) - G 0 = ∫ u, P.weight j u * (G u - G 0) := by
    simp only [mul_sub, integral_sub hi ((P.integrable_weight j).mul_const _),
      integral_mul_const, P.mass_weight, one_mul]
  rw [Real.dist_eq, heq]
  refine lt_of_le_of_lt (P.bound_weight j ?_) (half_lt_self hε)
  intro u hu
  have hmem (n : ℕ) (v : ℝ) (hv : P.ρ n v ≠ 0) : |v| < HeatField.scale n := by
    have h := P.support n (subset_tsupport _ (Function.mem_support.mpr hv))
    exact (abs_of_pos h.1).trans_lt h.2
  have h := mul_ne_zero_iff.mp hu
  rw [← Real.dist_eq]
  refine (he ?_).le
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
    sub_zero, sub_zero, max_lt_iff]
  exact ⟨(hmem _ _ h.1).trans hj,(hmem _ _ h.2).trans hk⟩

end UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile
end
