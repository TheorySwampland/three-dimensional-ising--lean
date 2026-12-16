module

public import UniqueCFT.Lattice.Strip.Window.GermMultiply
import Mathlib.Tactic.Ring

/-! Multiplication by a pair of bounded measured readings on the actual
two-copy realization. It suffices to prove the formula on elementary
products and then use the closed span defining the time-zero space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open MeasureTheory Entropy.Kosaki

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {X : Ω → Ξ} {f g : Ξ → ℝ}

theorem product_bound (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, |f x| ≤ C)
    (hc : ∃ C : ℝ, ∀ᵐ x ∂ρ, |g x| ≤ C) :
    ∃ K : ℝ, ∀ᵐ z ∂ρ.prod ρ, |f z.1 * g z.2| ≤ K := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD⟩ := hc
  refine ⟨C * D, ?_⟩
  have h₁ : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae hC, h₂.quasiMeasurePreserving.ae hD]
    with z hz hz'
  rw [abs_mul]
  exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)

private theorem invariant (hm : m ≤ m₀) (hf : Measurable[m] f) (hg : Measurable[m] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, |f x| ≤ C) (hc : ∃ C : ℝ, ∀ᵐ x ∂ρ, |g x| ≤ C)
    {A : Lp ℝ 2 (ρ.prod ρ) →L[ℝ] Lp ℝ 2 (ρ.prod ρ)}
    (hA : ∀ v, A v =ᵐ[ρ.prod ρ] fun z => (f z.1 * g z.2) * v z) :
    let P := lpMeas ℝ ℝ m 2 ρ
    productSpace P P ≤ (productSpace P P).comap A.toLinearMap := by
  obtain ⟨B, he⟩ := exists_mul (hf.mono hm le_rfl) hb
  obtain ⟨C, he'⟩ := exists_mul (hg.mono hm le_rfl) hc
  let P := lpMeas ℝ ℝ m 2 ρ
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)
  rintro _ ⟨a, ha, b, hb', rfl⟩
  have hmul : A (productVector a b) = productVector (B a) (C b) := by
    apply Lp.ext
    filter_upwards [hA (productVector a b), productVector_ae a b,
      productVector_ae_of (he a) (he' b)] with z hz hu hv
    rw [hz, hu, hv]
    ring
  change A (productVector a b) ∈ productSpace P P
  rw [hmul]
  exact productVector_mem (mul_adapted hf he ha) (mul_adapted hg he' hb')

variable [IsProbabilityMeasure μ]

/-- The product multiplier on the limiting Hilbert space intertwines
with multiplication by the observed densities on the original coupling. -/
theorem multiplier (hX : MeasurePreserving X μ ρ) (hm : m ≤ m₀)
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, |f x| ≤ C) (hc : ∃ C : ℝ, ∀ᵐ x ∂ρ, |g x| ≤ C) :
    let P := lpMeas ℝ ℝ m 2 ρ
    ∃ M : Space P →L[ℝ] Space P, ∀ a,
      embed hX P (M a) =ᵐ[μ.prod μ] fun z => (f (X z.1) * g (X z.2)) * embed hX P a z := by
  let P := lpMeas ℝ ℝ m 2 ρ
  let E := productSpace P P
  have hfg : Measurable (fun z : Ξ × Ξ => f z.1 * g z.2) :=
    ((hf.mono hm le_rfl).comp measurable_fst).mul ((hg.mono hm le_rfl).comp measurable_snd)
  obtain ⟨A, hA⟩ := exists_mul hfg (product_bound hb hc)
  let M := (A.comp E.subtypeL).codRestrict E (fun a => invariant hm hf hg hb hc hA a.property)
  refine ⟨M, fun a => ?_⟩
  have he (v : Space P) : embed hX P v =ᵐ[μ.prod μ] fun z => v.val (X z.1, X z.2) :=
    Lp.coeFn_compMeasurePreserving v.val (hX.prod hX)
  have h₁ : (M a).val =ᵐ[ρ.prod ρ] fun z => (f z.1 * g z.2) * a.val z := hA a.val
  filter_upwards [he (M a), he a, (hX.prod hX).quasiMeasurePreserving.ae_eq_comp h₁]
    with z hz hu hv
  rw [hz, hu]
  exact hv

end UniqueCFT.StripWindow.Germ
end
