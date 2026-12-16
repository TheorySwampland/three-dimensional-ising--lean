module

public import UniqueCFT.Entropy.Kosaki.GermPrediction
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-! Bounded scalar witnesses and their realization in a bulk L² subspace.
Both a factor map to the limiting field law and a sub-sigma-algebra on
the original coupling are supported. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

section

variable [IsProbabilityMeasure μ] {C : ℝ} {W : Ω → ℝ}

theorem bounded_lpMeas (hm : m ≤ mΩ) (hC : 0 ≤ C)
    (hw : Measurable[m] W) (hb : ∀ ω, |W ω| ≤ C) :
    ∃ b ∈ lpMeas ℝ ℝ m 2 μ, ‖b‖ ≤ C ∧ b =ᵐ[μ] W := by
  have hmem : MemLp W 2 μ := MemLp.of_bound (hw.mono hm le_rfl).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  refine ⟨hmem.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hw.stronglyMeasurable.aestronglyMeasurable.congr hmem.coeFn_toLp.symm), ?_, hmem.coeFn_toLp⟩
  have ha : ∀ᵐ ω ∂μ, ‖hmem.toLp _ ω‖ ≤ C := by
    filter_upwards [hmem.coeFn_toLp] with ω hω
    rw [hω, Real.norm_eq_abs]
    exact hb _
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hC ha

/-- The observation is the inclusion of the bulk subspace on the same
coupling. -/
theorem bounded_lpMeas_subtype (hm : m ≤ mB) (hB : mB ≤ mΩ)
    (hC : 0 ≤ C) (hw : Measurable[m] W) (hb : ∀ ω, |W ω| ≤ C) :
    let B := lpMeas ℝ ℝ mB 2 μ
    ∃ b ∈ (lpMeas ℝ ℝ m 2 μ).comap B.subtype, ‖b‖ ≤ C ∧ B.subtypeₗᵢ b =ᵐ[μ] W := by
  obtain ⟨b, h, hn, he⟩ := bounded_lpMeas (μ := μ) (hm.trans hB) hC hw hb
  have hh : b ∈ lpMeas ℝ ℝ mB 2 μ := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hw.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable.congr he.symm)
  exact ⟨⟨b, hh⟩, h, hn, he⟩

omit [IsProbabilityMeasure μ] in
/-- A measurable witness on the pullback of a local sigma-algebra is a
bounded vector on the field law. Clip outside the image of the sample
to avoid any support or surjectivity assumption on the sample map. -/
theorem bounded_lpMeas_pullback {Ξ : Type*} {n : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {Z : Ω → Ξ} (hZ : MeasurePreserving Z μ ν)
    (hm : n ≤ mΞ) (hC : 0 ≤ C)
    (hw : Measurable[MeasurableSpace.comap Z n] W) (hb : ∀ ω, |W ω| ≤ C) :
    ∃ b ∈ lpMeas ℝ ℝ n 2 ν, ‖b‖ ≤ C ∧ Lp.compMeasurePreservingₗᵢ ℝ Z hZ b =ᵐ[μ] W := by
  obtain ⟨f, hf, he⟩ := Measurable.exists_eq_measurable_comp (mY := n) (f := Z) hw
  let g (ξ : Ξ) := min C (max (-C) (f ξ))
  have hg : Measurable[n] g := measurable_const.min (measurable_const.max hf)
  have hg' (ξ : Ξ) : |g ξ| ≤ C :=
    abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hw' : g ∘ Z = W := by
    funext ω
    have h : W ω = f (Z ω) := congrFun he ω
    obtain ⟨hl, hu⟩ := abs_le.mp (hb ω)
    simp only [Function.comp_apply, g, ← h, max_eq_right hl, min_eq_right hu]
  obtain ⟨b, h, hn, hb'⟩ := bounded_lpMeas (μ := ν) hm hC hg hg'
  refine ⟨b, h, hn, ?_⟩
  rw [← hw']
  exact (Lp.coeFn_compMeasurePreserving b hZ).trans (hZ.quasiMeasurePreserving.ae_eq_comp hb')

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {Q : ℕ → Submodule ℝ (Lp ℝ 2 μ)}
    [∀ n, (Q n).HasOrthogonalProjection] {N : Submodule ℝ E} {x a : E} {C : ℝ}

theorem LocalWitness.of_integral
    (h : ∀ ε : ℝ, 0 < ε → ∃ (u : ℕ → Lp ℝ 2 μ) (G F : ℕ → Ω → ℝ),
      Tendsto u atTop (𝓝 (J a)) ∧ (∀ n, u n =ᵐ[μ] G n) ∧
      (∀ n, (Q n).starProjection (J x) =ᵐ[μ] F n) ∧
      ∀ᶠ n in atTop, ∃ b ∈ N, ‖b‖ ≤ C ∧ ∃ W : Ω → ℝ, J b =ᵐ[μ] W ∧
        |(∫ ω, G n ω * F n ω ∂μ) - ∫ ω, G n ω * W ω ∂μ| ≤ ε) :
    LocalWitness J Q N C x a := by
  apply of_moving
  intro ε hε
  obtain ⟨u, G, F, ht, hg, hf, hw⟩ := h ε hε
  refine ⟨u, ht, ?_⟩
  filter_upwards [hw] with n hn
  obtain ⟨b, hb, hb', W, he, hnear⟩ := hn
  have hpair (v : Lp ℝ 2 μ) (f : Ω → ℝ) (hv : v =ᵐ[μ] f) :
      ⟪u n, v⟫ = ∫ ω, G n ω * f ω ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg n, hv] with ω h₁ h₂
    rw [h₁, h₂, Real.inner_apply]
  exact ⟨b, hb, hb', by rw [hpair _ _ (hf n), hpair _ _ he]; exact hnear⟩

/-- Integral version with a bounded measurable witness at each index. -/
theorem LocalWitness.of_measurable
    (hr : ∀ W : Ω → ℝ, Measurable[m] W → (∀ ω, |W ω| ≤ C) →
      ∃ b ∈ N, ‖b‖ ≤ C ∧ J b =ᵐ[μ] W)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (u : ℕ → Lp ℝ 2 μ) (G F : ℕ → Ω → ℝ),
      Tendsto u atTop (𝓝 (J a)) ∧ (∀ n, u n =ᵐ[μ] G n) ∧
      (∀ n, (Q n).starProjection (J x) =ᵐ[μ] F n) ∧
      ∀ᶠ n in atTop, ∃ W : Ω → ℝ, Measurable[m] W ∧ (∀ ω, |W ω| ≤ C) ∧
        |(∫ ω, G n ω * F n ω ∂μ) - ∫ ω, G n ω * W ω ∂μ| ≤ ε) :
    LocalWitness J Q N C x a := by
  apply of_integral
  intro ε hε
  obtain ⟨u, G, F, ht, hg, hf, hw⟩ := h ε hε
  refine ⟨u, G, F, ht, hg, hf, ?_⟩
  filter_upwards [hw] with n hn
  obtain ⟨W, hW, hb, hnear⟩ := hn
  obtain ⟨b, hN, hb', he⟩ := hr W hW hb
  exact ⟨b, hN, hb', W, he, hnear⟩

end UniqueCFT.Entropy.Kosaki
end
