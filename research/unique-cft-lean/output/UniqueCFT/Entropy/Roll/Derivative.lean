module

public import UniqueCFT.Entropy.Roll.Price
public import UniqueCFT.Entropy.Roll.Regular
public import UniqueCFT.Entropy.SweepCover

/-! At differentiability points the thin-shell margin can be removed
after taking the one-sided derivative. The cutoff stays fixed during
both limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Set MeasureTheory Filter Real
open scoped Topology

variable {S : Finset Site → ℝ} {M d r κ a b s β δ : ℝ} {P : Set ℂ}

private theorem continuous_difference {μ : Measure ℝ} {f : ℝ → ℝ}
    (hs : Integrable sin μ) (hi : Integrable (fun φ => sin φ * f φ) μ) :
    Continuous (fun c => ∫ φ, sin φ * (c - f φ) ∂μ) := by
  have he (c : ℝ) : (∫ φ, sin φ * (c - f φ) ∂μ) =
      (∫ φ, sin φ ∂μ) * c - ∫ φ, sin φ * f φ ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (hs.mul_const c) hi, integral_mul_const]
  simp_rw [he]
  exact (continuous_const.mul continuous_id).sub continuous_const

private theorem continuous_bounded {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hm : ∀ x, |f x| ≤ M) :
    Continuous (fun c => ∫ φ, sin φ * (c - f φ) ∂μ) := by
  apply continuous_difference
  · exact Integrable.of_bound measurable_sin.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  apply Integrable.of_bound (measurable_sin.mul hf).aestronglyMeasurable M
  filter_upwards with φ
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hm _)

theorem continuous_price (hm : SiteBound S M) (d r b β : ℝ) :
    Continuous (price S d r b β) := by
  have hx : Measurable (fun φ : ℝ => (b, φ)) := measurable_const.prodMk measurable_id
  have ha : Measurable (angular S d r b) := by
    simpa only [Function.comp_def, Function.uncurry] using (measurable_angular S d r).comp hx
  have hi := continuous_bounded (μ := volume.restrict (Ioc (β/2) (π-β/2))) ha
    (angular_bound hm d r b)
  exact hi.const_mul (d*r)

theorem price_limit (hm : SiteBound S M) (hr : 0 < r) (d b β : ℝ) :
    Tendsto (fun δ : ℝ => price S d r b β (rootMean S (r-δ))) (𝓝[>] 0)
      (𝓝 (price S d r b β (rootMean S r))) := by
  have hδ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (continuous_price hm d r b β).continuousAt.tendsto.comp
    ((rootMean_continuousAt hm hr).tendsto.comp (by simpa only [sub_zero] using hδ.const_sub r))

theorem deriv_le (g : Gap d (radius d r κ b s)) (hk : 0 < κ)
    (hβ : 0 ≤ β) (hβ' : β ≤ κ) (ha : 0 ≤ a) (hs : a ≤ s) (ht : s < b) (hb : b ≤ π/2)
    (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window P) (hp : P ⊆ region d r 0 a)
    (hi : P ∩ body d r κ a b s ⊆ ball (orbit d a) r)
    (hd : DifferentiableAt ℝ (charge S P d r κ a b) s) :
    deriv (charge S P d r κ a b) s ≤
      price S d (radius d r κ b s) b β (rootMean S (radius d r κ b s)) := by
  apply ge_of_tendsto (price_limit hm g.pos d b β)
  filter_upwards [Ioo_mem_nhdsGT g.pos] with δ hδ
  obtain ⟨ε, hε, hu⟩ := exists_thin hδ.1 hδ.2
  have hr : 0 < radius d r κ b s - r := by
    rw [radius, add_sub_cancel_left]
    exact mul_pos (mul_pos hk g.large) (sub_pos.mpr ht)
  apply le_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  have hz : Tendsto (fun v : ℝ => d*v) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul d
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht), hz.eventually (eventually_lt_nhds hε),
    hz.eventually (eventually_lt_nhds hr)] with v hv' hn he
  rw [smul_eq_mul, inv_mul_le_iff₀ hv'.1]
  have hp' := charge_le_price g hk hβ hβ' ha hs (le_add_of_nonneg_right hv'.1.le)
    (by linarith [hv'.2]) hb hu (by rw [add_sub_cancel_left]; exact hn.le)
    (by rw [add_sub_cancel_left]; exact he.le) h hv hm hw hp hi
  rw [add_sub_cancel_left] at hp'
  exact hp'

end UniqueCFT.Entropy.Sweep.Roll
end
