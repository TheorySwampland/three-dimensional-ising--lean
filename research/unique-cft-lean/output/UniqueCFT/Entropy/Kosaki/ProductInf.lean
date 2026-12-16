module

public import UniqueCFT.Entropy.Kosaki.GermProduct

/-! Decreasing projections converge strongly to the intersection.
On independent copies, the intersection of decreasing product spaces
is the closed span of products of the individual intersections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {U : ℕ → Submodule ℝ E} [∀ n, (U n).HasOrthogonalProjection]

theorem GermLimit.of_antitone (h : Antitone U) (he : (⨅ n, U n) = P) :
    GermLimit (LinearIsometry.id : E →ₗᵢ[ℝ] E) P U := by
  let V (n : ℕ) := (U n)ᗮ
  have hm : Monotone V := fun _ _ ht => orthogonal_le (h ht)
  have hc : (⨆ n, V n).topologicalClosure = Pᗮ := by
    rw [← orthogonal_orthogonal_eq_closure, ← iInf_orthogonal]
    simp only [V, orthogonal_orthogonal, he]
  intro u x hu
  refine projection_tendsto_of_dense dense_univ ?_ hu
  intro y _
  have ht := (projection_exhaustion hm hc y).const_sub y
  simpa only [V, starProjection_orthogonal_val, sub_sub_cancel, LinearIsometry.id_apply] using ht

omit [CompleteSpace E] in
theorem GermLimit.inf_le (h : GermLimit (LinearIsometry.id : E →ₗᵢ[ℝ] E) P U) :
    (⨅ n, U n) ≤ P := by
  intro x hx
  have he (n : ℕ) : (U n).starProjection x = x :=
    starProjection_eq_self_iff.mpr ((Submodule.mem_iInf _).mp hx _)
  apply starProjection_eq_self_iff.mp
  refine tendsto_nhds_unique (h (u := fun _ => x) (x := x) tendsto_const_nhds) ?_
  simpa only [he] using (tendsto_const_nhds (f := atTop) (x := x))

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}

theorem productSpace_mono {P P' : Submodule ℝ (Lp ℝ 2 μ)} {Q Q' : Submodule ℝ (Lp ℝ 2 ν)}
    (hp : P ≤ P') (hq : Q ≤ Q') : productSpace P Q ≤ productSpace P' Q' := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact productVector_mem (hp hx) (hq hy)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : ℕ → Submodule ℝ (Lp ℝ 2 μ)} {N : ℕ → Submodule ℝ (Lp ℝ 2 ν)}
    [∀ n, (M n).HasOrthogonalProjection] [∀ n, (N n).HasOrthogonalProjection]
    {A : Submodule ℝ (Lp ℝ 2 μ)} {B : Submodule ℝ (Lp ℝ 2 ν)}
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]

theorem productSpace_iInf (hm : Antitone M) (hn : Antitone N)
    (ha : (⨅ n, M n) = A) (hb : (⨅ n, N n) = B) :
    (⨅ n, productSpace (M n) (N n)) = productSpace A B := by
  refine le_antisymm ?_ (le_iInf fun n => productSpace_mono
    (ha.ge.trans (iInf_le _ n)) (hb.ge.trans (iInf_le _ n)))
  apply GermLimit.inf_le
  exact GermLimit.prod (L := LinearIsometry.id) (fun _ _ => rfl)
    (GermLimit.of_antitone hm ha) (GermLimit.of_antitone hn hb)

end UniqueCFT.Entropy.Kosaki
end
