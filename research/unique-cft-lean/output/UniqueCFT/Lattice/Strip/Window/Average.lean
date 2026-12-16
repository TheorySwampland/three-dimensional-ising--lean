module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-sided convergence of sampled information after taking a mean.

The threshold for pointwise estimates may depend on the observation
frame. Only an eventual one-sided bound is uniform over frames. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Filter MeasureTheory
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {F : ℕ → α → ℝ} {M J y : ℝ}

/-- The excess above a strict target eventually vanishes at almost every
sample. Its positive part has a uniform integrable bound. -/
theorem average_upper (hi : ∀ n, Integrable (F n) μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, F n ω ≤ M)
    (h : ∀ z : ℝ, J < z → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F n ω < z) (hy : J < y) :
    ∀ᶠ n in atTop, (∫ ω, F n ω ∂μ) < y := by
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  let G (n : ℕ) (ω : α) := max (F n ω - z) 0
  have hg (n : ℕ) : Integrable (G n) μ :=
    ((hi n).sub (integrable_const z)).sup (integrable_const (0 : ℝ))
  have ht : Tendsto (fun n => ∫ ω, G n ω ∂μ) atTop (𝓝 0) := by
    have h₁ : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ max (M - z) 0 := by
      filter_upwards [hb] with n hn
      filter_upwards [hn] with ω hω
      unfold G
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub hω le_rfl) le_rfl
    have h₂ : ∀ᵐ ω ∂μ, Tendsto (fun n => G n ω) atTop (𝓝 0) := by
      filter_upwards [h z hz] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn.le)).symm
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := G) (f := fun _ => (0 : ℝ)) (fun _ => max (M - z) 0)
      (.of_forall fun n => (hg n).aestronglyMeasurable) h₁ (integrable_const _) h₂
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hz')] with n hn
  have hm : (∫ ω, F n ω - z ∂μ) ≤ ∫ ω, G n ω ∂μ :=
    integral_mono ((hi n).sub (integrable_const z)) (hg n) (fun _ => le_max_left _ _)
  rw [integral_sub (hi n) (integrable_const z), integral_const, probReal_univ, one_smul] at hm
  exact (sub_lt_sub_iff_right z).mp (hm.trans_lt hn)

theorem average_lower (hi : ∀ n, Integrable (F n) μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, M ≤ F n ω)
    (h : ∀ z : ℝ, z < J → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, z < F n ω) (hy : y < J) :
    ∀ᶠ n in atTop, y < ∫ ω, F n ω ∂μ := by
  have hu := average_upper (μ := μ) (F := fun n ω => -F n ω) (M := -M)
    (fun n => (hi n).neg)
    (hb.mono fun _ hn => hn.mono fun _ hω => neg_le_neg hω)
    (fun z hz => (h (-z) (neg_lt.mp hz)).mono fun _ hω =>
      hω.mono fun _ hn => neg_lt.mp hn) (neg_lt_neg hy)
  simpa only [integral_neg, neg_lt_neg_iff] using hu

end UniqueCFT.StripWindow
end
