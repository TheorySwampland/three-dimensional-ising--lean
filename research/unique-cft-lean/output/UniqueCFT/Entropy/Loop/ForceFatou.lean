module

public import UniqueCFT.Entropy.Loop.ForceStep

/-! Transfer a converging family of upper bounds through a nonnegative
integral. Integrability of the limiting reading follows simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open MeasureTheory Filter
open scoped Topology ENNReal

theorem integral_limit {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {c : ℕ → ℝ} {C : ℝ} (hi : ∀ n, Integrable (f n) μ) (hp : ∀ n x, 0 ≤ f n x)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hu : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ c n) (hc : Tendsto c atTop (𝓝 C)) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have hg : 0 ≤ᵐ[μ] g :=
    Eventually.of_forall fun x => ge_of_tendsto (ht x) (Eventually.of_forall fun n => hp n x)
  have hm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
      (Eventually.of_forall ht)
  have hC : 0 ≤ C := ge_of_tendsto hc
    (hu.mono fun n hn => (integral_nonneg (hp n)).trans hn)
  have he (x : ℝ) : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop
      (𝓝 (ENNReal.ofReal (g x))) := (ENNReal.continuous_ofReal.tendsto _).comp (ht x)
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hc
  have hl : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono fun x => (he x).liminf_eq.symm.le).trans ?_
    refine (lintegral_liminf_le' (u := atTop)
      (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    refine (liminf_le_liminf ?_).trans_eq hlim.liminf_eq
    filter_upwards [hu] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal hn
  have hj : Integrable g μ := ⟨hm, (hasFiniteIntegral_iff_ofReal hg).mpr
    (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj hg, ENNReal.ofReal_le_ofReal_iff hC] at hl
  exact ⟨hj, hl⟩

end UniqueCFT.Entropy.Sweep.Shoulder
end
