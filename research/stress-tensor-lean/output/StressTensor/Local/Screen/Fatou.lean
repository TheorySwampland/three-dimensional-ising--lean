module

public import StressTensor.Local.Screen.Limit
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Pass to the lower limit under a changing report law. No uniform
bound on the report density or on its reciprocal is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology ENNReal

private theorem lower_product {a L : ℝ} {q f : ℕ → ℝ} (ha : 0 ≤ a)
    (hq : ∀ n, 0 ≤ q n) (ht : Tendsto q atTop (𝓝 a))
    (hf : ∀ n, 0 ≤ f n) (hL : ∀ n, f n ≤ L) :
    ENNReal.ofReal (a * liminf f atTop) ≤
      liminf (fun n => ENNReal.ofReal (q n * f n)) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (.of_forall hL)
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (.of_forall hf)
  have he : ENNReal.ofReal (liminf f atTop) =
      liminf (fun n => ENNReal.ofReal (f n)) atTop :=
    ENNReal.ofReal_mono.map_limsInf_of_continuousAt (F := map f atTop)
      ENNReal.continuous_ofReal.continuousAt hu.isCoboundedUnder_ge hl
  have ht' : Tendsto (fun n => ENNReal.ofReal (q n)) atTop (𝓝 (ENNReal.ofReal a)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ht
  rw [ENNReal.ofReal_mul ha, he, ← ht'.liminf_eq]
  simp_rw [ENNReal.ofReal_mul (hq _)]
  exact ENNReal.le_liminf_mul

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
  {q f : ℕ → X → ℝ} {A L : ℝ}

private theorem integrable_bounded {ν : Measure X} [IsFiniteMeasure ν] {g : X → ℝ}
    (hg : Measurable g) (hp : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ L) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable L (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
    exact hb x)

/-- A density can vary even though its limiting law is the genuine prior.
The costs only require upper and lower bounds and measurability. -/
theorem mean_liminf (hu : IsDensity μ u) (hp : ∀ x, 0 ≤ u x)
    (hq : ∀ n, IsDensity μ (q n)) (hm : ∀ n, Measurable (q n))
    (hn : ∀ n x, 0 ≤ q n x) (ht : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hf : ∀ n, Measurable (f n)) (h0 : ∀ n x, 0 ≤ f n x) (hL : ∀ n x, f n x ≤ L)
    (hA : 0 ≤ A) (hb : ∀ᶠ n in atTop, (∫ x, f n x ∂densityMeasure μ (q n)) ≤ A) :
    (∫ x, liminf (fun n => f n x) atTop ∂densityMeasure μ u) ≤ A := by
  let v := fun x => liminf (fun n => f n x) atTop
  let F := fun n x => q n x * f n x
  have hF (n : ℕ) : Measurable (F n) := (hm n).mul (hf n)
  have hv : Measurable v := Measurable.liminf hf
  have hv0 (x : X) : 0 ≤ v x := by
    have hu' : IsBoundedUnder (· ≤ ·) atTop (fun n => f n x) :=
      isBoundedUnder_of_eventually_le (.of_forall fun n => hL n x)
    exact le_liminf_of_le hu'.isCoboundedUnder_ge (.of_forall fun n => h0 n x)
  have hvL (x : X) : v x ≤ L := by
    have hl' : IsBoundedUnder (· ≥ ·) atTop (fun n => f n x) :=
      isBoundedUnder_of_eventually_ge (.of_forall fun n => h0 n x)
    refine liminf_le_of_le hl' fun a ha => ?_
    obtain ⟨n, hn⟩ := ha.exists
    exact hn.trans (hL n x)
  have lim : (∫⁻ x, ENNReal.ofReal (u x * v x) ∂μ) ≤ ENNReal.ofReal A := by
    refine (lintegral_mono fun x => lower_product (hp x) (fun n => hn n x) (ht x)
      (fun n => h0 n x) (fun n => hL n x)).trans ?_
    refine (lintegral_liminf_le (u := atTop) (fun n => (hF n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [hb] with n h
    let _ := (hq n).isProbabilityMeasure
    have hi : Integrable (F n) μ := ((hq n).integrable_densityMeasure_iff _).mp
      (integrable_bounded (hf n) (h0 n) (hL n))
    have hnn : 0 ≤ᵐ[μ] F n := .of_forall fun x => mul_nonneg (hn n x) (h0 n x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    rw [(hq n).integral_densityMeasure] at h
    exact ENNReal.ofReal_le_ofReal h
  let _ := hu.isProbabilityMeasure
  have hi := (hu.integrable_densityMeasure_iff v).mp (integrable_bounded hv hv0 hvL)
  have hnn : 0 ≤ᵐ[μ] (fun x => u x * v x) := .of_forall fun x => mul_nonneg (hp x) (hv0 x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ENNReal.ofReal_le_ofReal_iff hA] at lim
  rw [hu.integral_densityMeasure]
  exact lim

end StressTensor.Local.Screen
end
