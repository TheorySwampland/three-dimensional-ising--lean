module

public import UniqueCFT.Observation.Entropy.Sum
public import UniqueCFT.Observation.FiniteDifference.Covariance

/-! A square-integral estimate under a changing density can be
passed to the limit along any cofinal subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {u g : X → ℝ} {q f : ℕ → X → ℝ} {A : ℝ}

theorem L2Bound.of_density_limit (hu : IsDensity μ u) (hg : Measurable g)
    (hf : ∀ n, Measurable (f n)) (hq : ∀ n, Measurable (q n))
    (ht : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hs : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∃ᶠ n in atTop, IsDensity μ (q n) ∧ L2Bound (densityMeasure μ (q n)) (f n) A) :
    L2Bound (densityMeasure μ u) g A := by
  have hA : 0 ≤ A := by
    obtain ⟨n, _, hn⟩ := hb.exists
    exact hn.nonneg
  let Xn (n : ℕ) (x : X) := q n x * (f n x)^2
  let Y (x : X) := u x * (g x)^2
  have hm (n : ℕ) : Measurable (Xn n) := (hq n).mul ((hf n).pow_const _)
  have hY : AEMeasurable Y μ := hu.integrable.aemeasurable.mul ((hg.pow_const _).aemeasurable)
  have hY0 : 0 ≤ᵐ[μ] Y := hu.positive.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)
  have hl : (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) ≤ ENNReal.ofReal (A ^ 2) := by
    have he (x : X) : Tendsto (fun n => ENNReal.ofReal (Xn n x)) atTop
        (𝓝 (ENNReal.ofReal (Y x))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((ht x).mul ((hs x).pow 2))
    refine le_trans (lintegral_mono fun x => (he x).liminf_eq.symm.le) ?_
    refine (lintegral_liminf_le (u := atTop) (fun n => (hm n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' ?_)
    refine hb.mono fun n h => ?_
    have hi : Integrable (Xn n) μ := (h.1.integrable_densityMeasure_iff _).mp
      h.2.memLp.integrable_sq
    have hn : 0 ≤ᵐ[μ] Xn n := h.1.positive.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)
    have hh := h.2.integral_le
    rw [h.1.integral_densityMeasure] at hh
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal hh
  have hi : Integrable Y μ := ⟨hY.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hY0).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hlp : MemLp g 2 (densityMeasure μ u) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hu.integrable_densityMeasure_iff _).mpr hi)
  refine L2Bound.of_integral_le hlp hA ?_
  rw [hu.integral_densityMeasure]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hY0, ENNReal.ofReal_le_ofReal_iff
    (sq_nonneg A)] at hl
  exact hl

end UniqueCFT.Observation
end
