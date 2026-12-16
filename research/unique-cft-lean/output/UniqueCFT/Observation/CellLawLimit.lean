module

public import UniqueCFT.Observation.CellLaw

/-!
# Fatou's lemma for varying finite priors with independent noise

All laws are compared using a single noise measure. The limiting
weights need not have full support, and no dominating function for the
changing observables is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory
open scoped ENNReal Topology

variable {S X : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSpace X]
  (μ : Measure X) [SFinite μ]

theorem lintegral_finiteLaw_prod (p : S → ℝ) {f : S × X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂(finiteLaw p).prod μ) = ∫⁻ x, ∑ s, ENNReal.ofReal (p s) * f (s,x) ∂μ := by
  rw [finiteLaw, Measure.prod_sum_left, lintegral_sum_measure, tsum_fintype,
    lintegral_finsetSum (f := fun s x => ENNReal.ofReal (p s) * f (s,x)) _ (fun _ _ => measurable_const.mul (hf.comp measurable_prodMk_left))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.prod_smul_left, Measure.dirac_prod, lintegral_smul_measure,
    lintegral_map hf measurable_prodMk_left,
    lintegral_const_mul (f := fun x => f (s,x)) _ (hf.comp measurable_prodMk_left)]
  rfl

variable {q : ℕ → S → ℝ} {p : S → ℝ} {f : ℕ → S × X → ℝ} {g : S × X → ℝ}

/-- Lower semicontinuity under pointwise convergence of weights and tests. -/
theorem lintegral_finiteLaw_le_liminf
    (hq : ∀ s, Tendsto (fun n => q n s) atTop (𝓝 (p s)))
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    (∫⁻ t, ‖g t‖ₑ ∂(finiteLaw p).prod μ) ≤
      liminf (fun n => ∫⁻ t, ‖f n t‖ₑ ∂(finiteLaw (q n)).prod μ) atTop := by
  let A (n : ℕ) (x : X) := ∑ s, ENNReal.ofReal (q n s) * ‖f n (s,x)‖ₑ
  have hm (n : ℕ) : Measurable (A n) := Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (((hf n).comp measurable_prodMk_left).eNorm)
  have hh (x : X) : Tendsto (fun n => A n x) atTop
      (𝓝 (∑ s, ENNReal.ofReal (p s) * ‖g (s,x)‖ₑ)) := by
    refine tendsto_finsetSum _ fun s _ => ?_
    exact (ENNReal.tendsto_mul (.inr (eNorm_ne_top)) (.inr ENNReal.ofReal_ne_top)).comp
      (((ENNReal.continuous_ofReal.tendsto _).comp (hq s)).prodMk_nhds (ht (s,x)).eNorm)
  rw [lintegral_finiteLaw_prod μ p hg.eNorm]
  simp_rw [fun n => lintegral_finiteLaw_prod μ (q n) (hf n).eNorm]
  refine le_trans ?_ (lintegral_liminf_le (u := atTop) hm)
  exact lintegral_mono fun x => (hh x).liminf_eq.symm.le

theorem integrable_limit_finiteLaw {B : ℝ}
    (hq : ∀ s, Tendsto (fun n => q n s) atTop (𝓝 (p s)))
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (ht : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hb : ∀ᶠ n in atTop, Integrable (f n) ((finiteLaw (q n)).prod μ) ∧
      (∫ t, |f n t| ∂(finiteLaw (q n)).prod μ) ≤ B) :
    Integrable g ((finiteLaw p).prod μ) ∧ (∫ t, |g t| ∂(finiteLaw p).prod μ) ≤ B := by
  have hB : 0 ≤ B := by
    obtain ⟨n, _, hn⟩ := hb.exists
    exact (integral_nonneg fun _ => abs_nonneg _).trans hn
  have hl : (∫⁻ t, ‖g t‖ₑ ∂(finiteLaw p).prod μ) ≤ ENNReal.ofReal B := by
    refine (lintegral_finiteLaw_le_liminf μ hq hf hg ht).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [hb] with n hn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hn.1]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hn.2)
  have hi : Integrable g ((finiteLaw p).prod μ) :=
    ⟨hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.ofReal_le_ofReal_iff hB] at hl
  exact ⟨hi, by simpa only [Real.norm_eq_abs] using hl⟩

end UniqueCFT.Observation
end
