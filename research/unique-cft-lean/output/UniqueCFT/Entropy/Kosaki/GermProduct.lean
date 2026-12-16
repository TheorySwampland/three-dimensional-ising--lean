module

public import UniqueCFT.Entropy.Kosaki.ProductRecord
public import UniqueCFT.Entropy.Kosaki.GermRegion

/-! Strong transport of conditional projections to the pair of
independent bulk copies. The convergence assumption on each factor
is needed only at vectors from the bulk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

theorem GermLimit.congr {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : E →ₗᵢ[ℝ] H}
    {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q R : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    [∀ n, (R n).HasOrthogonalProjection] (h : GermLimit J P Q)
    (he : ∀ n, Q n = R n) : GermLimit J P R := by
  cases funext he
  exact h

variable {Ω Ξ X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Ξ} {ρ : Measure X} {τ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    {P : Submodule ℝ (Lp ℝ 2 ρ)} {Q : Submodule ℝ (Lp ℝ 2 τ)}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {x : Ω → X} {y : Ξ → Y}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] in
theorem productVector_comp (hx : MeasurePreserving x μ ρ) (hy : MeasurePreserving y ν τ)
    (a : Lp ℝ 2 ρ) (b : Lp ℝ 2 τ) :
    Lp.compMeasurePreservingₗᵢ ℝ _ (hx.prod hy) (productVector a b) =
      productVector (Lp.compMeasurePreservingₗᵢ ℝ _ hx a)
        (Lp.compMeasurePreservingₗᵢ ℝ _ hy b) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ (hx.prod hy)).trans
    (((hx.prod hy).quasiMeasurePreserving.ae_eq_comp (productVector_ae a b)).trans
      (productVector_ae_of (Lp.coeFn_compMeasurePreserving a hx)
        (Lp.coeFn_compMeasurePreserving b hy)).symm)

theorem GermLimit.prod {U : ℕ → Submodule ℝ (Lp ℝ 2 μ)}
    {V : ℕ → Submodule ℝ (Lp ℝ 2 ν)} [∀ n, (U n).HasOrthogonalProjection]
    [∀ n, (V n).HasOrthogonalProjection]
    {J : Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℝ 2 μ} {K : Lp ℝ 2 τ →ₗᵢ[ℝ] Lp ℝ 2 ν}
    {L : Lp ℝ 2 (ρ.prod τ) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ν)}
    (hL : ∀ a b, L (productVector a b) = productVector (J a) (K b))
    (h : GermLimit J P U) (g : GermLimit K Q V) :
    GermLimit L (productSpace P Q) (fun n => productSpace (U n) (V n)) := by
  have hd : Dense ((Submodule.span ℝ
      (productSet (⊤ : Submodule ℝ (Lp ℝ 2 ρ)) (⊤ : Submodule ℝ (Lp ℝ 2 τ)))) :
      Set (Lp ℝ 2 (ρ.prod τ))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr productSpace_top
  intro u a hu
  refine projection_tendsto_of_dense hd ?_ hu
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, _, b, _, rfl⟩ := hw
    simp only [hL, productSpace_project]
    exact productVector_tendsto
      (h (u := fun _ => J a) (x := a) tendsto_const_nhds)
      (g (u := fun _ => K b) (x := b) tendsto_const_nhds)
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
  | smul c a _ ha => simpa only [map_smul] using ha.const_smul c

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    [∀ n, MeasurableSingletonClass (A n)] [∀ n, MeasurableSingletonClass (B n)]
    {z : ∀ n, Ω → A n} {w : ∀ n, Ξ → B n}

/-- The pair of finite records reads one independent copy per side. -/
theorem GermLimit.record_prod (hx : MeasurePreserving x μ ρ) (hy : MeasurePreserving y ν τ)
    (hz : ∀ n, Measurable (z n)) (hw : ∀ n, Measurable (w n))
    (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ _ hx) P (fun n => recordSpace μ (hz n)))
    (g : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ _ hy) Q (fun n => recordSpace ν (hw n))) :
    GermLimit (Lp.compMeasurePreservingₗᵢ ℝ _ (hx.prod hy)) (productSpace P Q)
      (fun n => recordSpace (μ.prod ν)
        (((hz n).comp measurable_fst).prodMk ((hw n).comp measurable_snd))) := by
  exact GermLimit.congr (GermLimit.prod (productVector_comp hx hy) h g)
    (fun n => (recordSpace_prod μ ν (hz n) (hw n)).symm)

end UniqueCFT.Entropy.Kosaki
end
