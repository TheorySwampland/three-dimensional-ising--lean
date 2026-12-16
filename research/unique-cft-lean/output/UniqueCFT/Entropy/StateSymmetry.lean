module

public import UniqueCFT.Entropy.StateLimit

/-!
# Relabeling the infinite-volume square-root state

Invariance of the original cylinder probabilities suffices for a permutation
of sites to intertwine all finite density matrices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter MeasureTheory Matrix
open scoped Topology

variable {ι : Type*} {s t : Finset ι} (ν : ProbabilityMeasure (ι → Bool)) (e : ι ≃ ι)

/-- A permutation preserving every finite marginal of the classical law. -/
def CylinderInvariant : Prop :=
  ∀ (s : Finset ι) (x : Pattern s),
    ν.toMeasure.real ((fun ω => ω ∘ e) ⁻¹' cylinder x) = ν.toMeasure.real (cylinder x)

/-- Transport a finite pattern under a site permutation. -/
def relabel (s : Finset ι) : Pattern s ≃ Pattern (s.map e.toEmbedding) :=
  (Finset.equivMap e.toEmbedding s).arrowCongr (Equiv.refl Bool)

theorem cylinder_relabel (x : Pattern s) :
    cylinder (relabel e s x) = (fun ω => ω ∘ e) ⁻¹' cylinder x := by
  ext ω
  change readPattern _ ω = relabel e s x ↔ readPattern s (ω ∘ e) = x
  rw [← Equiv.symm_apply_eq]
  rfl

variable [DecidableEq ι] {ν e}

theorem CylinderInvariant.inter_cylinder (h : CylinderInvariant ν e) (hd : Disjoint s t)
    (x : Pattern s) (y : Pattern t) :
    ν.toMeasure.real (cylinder (relabel e s x) ∩ cylinder (relabel e t y)) =
      ν.toMeasure.real (cylinder x ∩ cylinder y) := by
  rw [cylinder_relabel, cylinder_relabel, ← Set.preimage_inter,
    ← cylinder_split_symm hd rfl]
  exact h _ _

theorem CylinderInvariant.reduction_relabel (h : CylinderInvariant ν e) (hd : Disjoint s t)
    (x y : Pattern s) :
    reduction ν (s.map e.toEmbedding) (t.map e.toEmbedding)
      (relabel e s x) (relabel e s y) = reduction ν s t x y := by
  rw [reduction_apply, reduction_apply, ← Equiv.sum_comp (relabel e t)]
  simp only [h.inter_cylinder hd]

omit [DecidableEq ι] in
theorem tendsto_map_sites (e : ι ≃ ι) :
    Tendsto (fun t : Finset ι => t.map e.toEmbedding) atTop atTop := by
  refine Monotone.tendsto_atTop_atTop (fun _ _ h => Finset.map_subset_map.mpr h) fun t => ?_
  refine ⟨t.map e.symm.toEmbedding, ?_⟩
  intro i hi
  exact Finset.mem_map.mpr ⟨e.symm i, Finset.mem_map_of_mem e.symm.toEmbedding hi,
    e.apply_symm_apply i⟩

theorem CylinderInvariant.localState_apply (h : CylinderInvariant ν e) (x y : Pattern s) :
    localState ν (s.map e.toEmbedding) (relabel e s x) (relabel e s y) =
      localState ν s x y := by
  apply tendsto_nhds_unique ((tendsto_reduction_apply ν (relabel e s x) (relabel e s y)).comp
    (tendsto_map_sites e))
  refine (tendsto_reduction_apply ν x y).congr (fun t => ?_)
  change reduction ν s (t \ s) x y = reduction ν _ (t.map _ \ s.map _) _ _
  rw [← Finset.map_sdiff, h.reduction_relabel disjoint_sdiff_self_right]

theorem CylinderInvariant.localState_reindex (h : CylinderInvariant ν e) (s : Finset ι) :
    localState ν (s.map e.toEmbedding) =
      Matrix.reindex (relabel e s) (relabel e s) (localState ν s) := by
  ext x y
  obtain ⟨x, rfl⟩ := (relabel e s).surjective x
  obtain ⟨y, rfl⟩ := (relabel e s).surjective y
  simp only [h.localState_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]

end UniqueCFT.Entropy
end
