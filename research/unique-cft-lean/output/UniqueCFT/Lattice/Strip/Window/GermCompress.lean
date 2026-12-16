module

public import UniqueCFT.Entropy.Kosaki.GermProduct
public import UniqueCFT.Entropy.Kosaki.ProductInf

/-! Restrict the limiting bulk space to a closed subspace containing
the retained germ. The projections of the finite observations do not
need to preserve this subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {U : ℕ → Submodule ℝ H} [∀ n, (U n).HasOrthogonalProjection]

theorem GermLimit.compress (h : GermLimit J Q U) (hle : Q ≤ P)
    [(Q.comap P.subtype).HasOrthogonalProjection] :
    GermLimit (J.comp P.subtypeₗᵢ) (Q.comap P.subtype) U := by
  intro u x hu
  let K := Q.comap P.subtype
  have he : Q.starProjection x.val = (K.starProjection x).val := by
    apply eq_starProjection_of_mem_of_inner_eq_zero
    · exact (K.orthogonalProjectionOnto x).property
    · intro y hy
      exact K.starProjection_inner_eq_zero x (⟨y, hle hy⟩ : P) hy
  change Tendsto _ _ (𝓝 (J (K.starProjection x).val))
  rw [← he]
  exact h (x := x.val) hu

/-- Constants belong to the limiting subspace of any family of
finite records realized by pullback along a probability map. -/
theorem GermLimit.constant {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {X : Ω → Ξ} (hx : MeasurePreserving X μ ρ)
    {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, MeasurableSpace (A n)]
    [∀ n, MeasurableSingletonClass (A n)] {z : ∀ n, Ω → A n}
    (hz : ∀ n, Measurable (z n)) {B : Submodule ℝ (Lp ℝ 2 ρ)} [B.HasOrthogonalProjection]
    (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ _ hx) B (fun n => recordSpace μ (hz n)))
    (c : ℝ) :
    ∃ x ∈ B, Lp.compMeasurePreservingₗᵢ ℝ _ hx x =ᵐ[μ] fun _ => c := by
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ hx
  let x := (memLp_const (μ := ρ) (p := 2) c).toLp _
  have hx' : J x =ᵐ[μ] fun _ => c :=
    (Lp.coeFn_compMeasurePreserving x hx).trans
      (hx.quasiMeasurePreserving.ae_eq_comp (memLp_const (μ := ρ) (p := 2) c).coeFn_toLp)
  have he (n : ℕ) : (recordSpace μ (hz n)).starProjection (J x) = J x := by
    apply starProjection_eq_self_iff.mpr
    exact ⟨fun _ => c, Lp.ext ((recordMap_ae μ (hz n) (fun _ => c)).trans hx'.symm)⟩
  have ht := h (x := x) (u := fun _ => J x) tendsto_const_nhds
  simp only [he] at ht
  exact ⟨x, starProjection_eq_self_iff.mp (J.injective (tendsto_nhds_unique ht tendsto_const_nhds)), hx'⟩

end UniqueCFT.Entropy.Kosaki
end
