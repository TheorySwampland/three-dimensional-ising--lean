module

public import UniqueCFT.Observation.MaskGrid
public import UniqueCFT.Observation.TilingVolume

/-! Reflection on the actual half-open dyadic masks. The exceptional set
of points on mesh faces is removed under the volume measure, before
evaluating any likelihood functional. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open Finset MeasureTheory

variable {N M K : ℕ}

theorem measurableSet_gridMask_boundary (N M K : ℕ) :
    MeasurableSet (gridMask N M K).boundary := by
  have he : (gridMask N M K).boundary =
      ⋃ p : ↥(grid N K), ⋃ (_ : p.val ∈ frozen N M K), tile (width N p.val.1) p.val.2 := by
    ext x
    simp [gridMask]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_tile _ _

theorem measurableSet_gridMask_region (M : ℕ) (S : Finset ↥(grid N K)) :
    MeasurableSet ((gridMask N M K).region S) :=
  (measurableSet_gridMask_boundary _ _ _).union
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_tile _ _)

variable (hN : 0 < N) (a : Fin 3) (c : ↥(grid N K)) (ho : c.val.2 ∈ ordinary N M c.val.1)

include hN ho

/-- No frozen cell contributes inside an ordinary local window. -/
theorem gridMask_window_disjoint :
    Disjoint (Window (width N c.val.1) M c.val.2) (gridMask N M K).boundary := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨p, hf, hp⟩
  exact (inPatch_of_tile hN c ho p hx hp).not_frozen ho hf

/-- Reflection transports exactly the masks induced by the permutation,
away from grid hyperplanes. -/
theorem gridMask_mirror_iff (S : Finset ↥(grid N K)) {x : Space}
    (hx : x ∈ Window (width N c.val.1) M c.val.2) (hoff : OffGrid (width N c.val.1) x) :
    reflect a (width N c.val.1) c.val.2 x ∈
      (gridMask N M K).region (S.map (gridMirror a c ho).toEmbedding) ↔
    x ∈ (gridMask N M K).region S := by
  have hd := Set.disjoint_left.mp (gridMask_window_disjoint hN c ho)
  rw [Mask.mem_region, Mask.mem_region, or_iff_right (hd (reflect_mem_window a hx)),
    or_iff_right (hd hx)]
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hp
    exact ⟨u, hu, (gridMirror_tile_iff hN a c ho u hx hoff).mp ht⟩
  · rintro ⟨u, hu, ht⟩
    exact ⟨_, mem_map_of_mem _ hu, (gridMirror_tile_iff hN a c ho u hx hoff).mpr ht⟩

/-- Every priority order and its reflected order give a pair of locally
reflected masks, with respect to the same Lebesgue reference measure. -/
theorem gridMask_mirror_ae (S : Finset ↥(grid N K)) :
    ∀ᵐ x ∂volume.restrict (Window (width N c.val.1) M c.val.2),
      reflect a (width N c.val.1) c.val.2 x ∈
        (gridMask N M K).region (S.map (gridMirror a c ho).toEmbedding) ↔
      x ∈ (gridMask N M K).region S := by
  filter_upwards [ae_restrict_mem (measurableSet_window _ _ _),
    ae_restrict_of_ae (ae_offGrid (width N c.val.1))] with x hx hoff
  exact gridMask_mirror_iff hN a c ho _ hx hoff

/-- For any local pair of signed likelihoods exchanging under reflection,
the corrected increment at an ordinary cell is reflection odd. -/
theorem gridMask_averageIncrement_odd {Ω : Type*} (P Q : Set Space → Ω → ℝ) {x y : Ω}
    (hex : ∀ E G : Set Space, MeasurableSet E → MeasurableSet G →
      (∀ᵐ u ∂volume.restrict (Window (width N c.val.1) M c.val.2),
        reflect a (width N c.val.1) c.val.2 u ∈ G ↔ u ∈ E) →
      P G y = Q E x ∧ Q G y = P E x) :
    averageIncrement ((P - Q) ∘ (gridMask N M K).region) c y =
      -averageIncrement ((P - Q) ∘ (gridMask N M K).region) c x := by
  apply averageIncrement_exchange (P ∘ (gridMask N M K).region) (Q ∘ (gridMask N M K).region)
    c (gridMirror a c ho) (gridMirror_self a c ho)
  · exact fun S => (hex _ _ (measurableSet_gridMask_region _ _) (measurableSet_gridMask_region _ _)
      (gridMask_mirror_ae hN a c ho S)).1
  · exact fun S => (hex _ _ (measurableSet_gridMask_region _ _) (measurableSet_gridMask_region _ _)
      (gridMask_mirror_ae hN a c ho S)).2

end UniqueCFT.Observation.Tiling
end
