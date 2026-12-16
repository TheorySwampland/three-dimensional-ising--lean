module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceProbe

/-! A uniform splitting for arbitrary sets of unit directions.
The transverse margin is bounded below independently of the set.
The accuracy of the balanced tests may depend on the margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set Metric Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {w : E} {S : Set E} {δ κ η ε : ℝ}

theorem Tests.lower (h : Tests S N δ η) (hk : κ ≤ δ) : Tests S N κ η := by
  intro v hv
  obtain ⟨g,hg,he,hl⟩ := h v hv
  exact ⟨g,hg,he,hl.trans_le (neg_le_neg hk)⟩

theorem Outer.lower (h : Outer S N w δ ε) (hk : κ ≤ δ) : Outer S N w κ ε :=
  fun g hg => (h g hg).imp_right (fun ht => hk.trans_lt ht)

theorem Tests.of_closure (h : Tests (closure S) N δ η) : Tests S N δ η := by
  intro v hv
  obtain ⟨g,hg,he,hl⟩ := h v hv
  have ho : IsOpen {u | ‖u-N.starProjection u‖ < η ∧ ⟪u,v⟫ < -δ} := by
    rw [Set.ofPred_and]
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_id'.sub N.starProjection.continuous).norm continuous_const
    exact isOpen_lt (continuous_id'.inner continuous_const) continuous_const
  obtain ⟨u,hu,hs⟩ := mem_closure_iff_nhds.mp hg _ (ho.mem_nhds ⟨he,hl⟩)
  exact ⟨u,hs,hu⟩

def Split (S : Set E) (κ ε : ℝ) (accuracy : ℝ → ℝ) : Prop :=
  ∃ δ ∈ Ioc κ 1, ∃ N : Submodule ℝ E, ∃ w ∈ Nᗮ, ‖w‖ ≤ 1 ∧
    Outer S N w δ ε ∧ Tests S N δ (accuracy δ)

theorem Split.of_closure {a : ℝ → ℝ} (h : Split (closure S) κ ε a) : Split S κ ε a := by
  obtain ⟨δ,hδ,N,w,hw,he,ho,ht⟩ := h
  exact ⟨δ,hδ,N,w,hw,he,fun g hg => ho g (subset_closure hg),ht.of_closure⟩

theorem split_near (S : Compacts E) (hε : 0 < ε) {a : ℝ → ℝ}
    (ha : ∀ d > (0:ℝ), 0 < a d) :
    ∀ᶠ p : ℝ × Compacts E in 𝓝 (0,S), Split (p.2 : Set E) p.1 ε a := by
  obtain ⟨d,hd,ht⟩ := probes S
  obtain ⟨w,hw,he,e,hh,ho⟩ := outer_near S hε
  let δ : ℝ := min d (min e 1)
  have hδ : 0 < δ := lt_min hd (lt_min hh zero_lt_one)
  have he' := min_le_right d (min e 1)
  filter_upwards [prod_mem_nhds (Iio_mem_nhds hδ) (ho.and (ht _ (ha _ hδ)))] with p hp
  exact ⟨δ,⟨hp.1,he'.trans (min_le_right _ _)⟩,normal S,w,hw,he,
    hp.2.1.lower (he'.trans (min_le_left _ _)),hp.2.2.lower (min_le_left _ _)⟩

theorem split (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hε : 0 < ε) {a : ℝ → ℝ}
    (ha : ∀ d > (0:ℝ), 0 < a d) :
    ∃ κ > (0:ℝ), ∀ S ⊆ sphere (0:E) 1, Split S κ ε a := by
  have hc := Compacts.isCompact_subsets_of_isCompact (isCompact_sphere (0:E) 1)
  have ht : ∀ᶠ κ in 𝓝 (0:ℝ), ∀ T ∈ {L : Compacts E | (L : Set E) ⊆ sphere (0:E) 1},
      Split (T : Set E) κ ε a :=
    hc.eventually_forall_of_forall_eventually (fun T _ => split_near T hε ha)
  obtain ⟨κ,hκ,h⟩ := exists_positive ht
  refine ⟨κ,hκ,fun S hs => Split.of_closure ?_⟩
  have hv := closure_minimal hs isClosed_sphere
  have hu := (isCompact_sphere (0:E) 1).of_isClosed_subset isClosed_closure hv
  exact h ⟨closure S,hu⟩ hv

end UniqueCFT.Rigidity.Velocity.Face
end
