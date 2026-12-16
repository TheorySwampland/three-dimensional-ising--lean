module

public import UniqueCFT.Observation.MaskSpaceGrid

/-! One common report that can first be cut to any local box and then
restricted to any revelation mask. The two families of projections
commute, so the second enlargement preserves the first stability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Finset

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}

theorem maskProjection_comm (hS : MeasurableSet S) (hT : MeasurableSet T) (f : Lp ℝ 2 μ) :
    maskProjection μ hS (maskProjection μ hT f) = maskProjection μ hT (maskProjection μ hS f) := by
  rw [maskProjection_inter, maskProjection_inter]
  exact maskProjection_congr _ _ (.of_forall fun _ => by rw [Set.inter_comm]) _

/-- Stability under one more projection is inherited from the initial
family, since it commutes with every mask. -/
theorem SpatialFamily.masked_stable_of_stable (F : SpatialFamily μ I)
    (E : J → Set X) (hE : ∀ j, MeasurableSet (E j)) (hinter : ∀ i j, ∃ k, E i ∩ E j = E k)
    (hs : StableMask F.span S) : StableMask (F.masked E hE).span S := by
  refine ⟨hs.measurable, ?_⟩
  have he : (F.masked E hE).span ≤
      Submodule.comap (maskProjection μ hs.measurable) (F.masked E hE).span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨_ | j, i⟩, rfl⟩
    · exact Submodule.mem_comap.mpr
        (F.span_le_masked E hE (hs.project _ (F.vector i).property))
    · apply Submodule.mem_comap.mpr
      change maskProjection μ hs.measurable ((F.masked E hE).vector (some j, i)).val ∈ _
      rw [← F.maskProjection_vector, maskProjection_comm]
      exact (F.masked_stable E hE hinter j).project _
        (F.span_le_masked E hE (hs.project _ (F.vector i).property))
  exact fun _ hx => he hx

namespace Tiling

variable {ν : Measure Space} {N M K : ℕ}

/-- Intersection of a finite subfamily of the local windows. -/
def windowIntersection (N M K : ℕ) (S : Finset ↥(grid N K)) : Set Space :=
  ⋂ p ∈ S, Window (width N p.val.1) M p.val.2

theorem measurableSet_windowIntersection (M : ℕ) (S : Finset ↥(grid N K)) :
    MeasurableSet (windowIntersection N M K S) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_window _ _ _

theorem windowIntersection_union (M : ℕ) (S T : Finset ↥(grid N K)) :
    windowIntersection N M K (S ∪ T) = windowIntersection N M K S ∩ windowIntersection N M K T := by
  ext x
  simp only [windowIntersection, Set.mem_iInter, mem_union, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- The window closure is finite because only the physical grid is used. -/
abbrev windowFamily (F : SpatialFamily ν I) (N M K : ℕ) :
    SpatialFamily ν (Option (Finset ↥(grid N K)) × I) :=
  F.masked (windowIntersection N M K) (measurableSet_windowIntersection M)

theorem span_le_windowFamily (F : SpatialFamily ν I) (N M K : ℕ) :
    F.span ≤ (windowFamily F N M K).span :=
  F.span_le_masked _ _

theorem windowFamily_stable (F : SpatialFamily ν I) (M : ℕ) (p : ↥(grid N K)) :
    StableMask (windowFamily F N M K).span (Window (width N p.val.1) M p.val.2) := by
  have he : windowIntersection N M K {p} = Window (width N p.val.1) M p.val.2 := by
    simp [windowIntersection]
  rw [← he]
  exact F.masked_stable _ _ (fun i j => ⟨_, (windowIntersection_union M i j).symm⟩) _

/-- Every local window cut and every visible-region mask acts on the
same finite Gaussian sample space. -/
abbrev globalFamily (F : SpatialFamily ν I) (N M K : ℕ) :=
  gridFamily (windowFamily F N M K) N M K

theorem globalFamily_window (F : SpatialFamily ν I) (hN : 0 < N) (M : ℕ) (p : ↥(grid N K)) :
    StableMask (globalFamily F N M K).span (Window (width N p.val.1) M p.val.2) :=
  (windowFamily F N M K).masked_stable_of_stable (gridMask N M K).region
    (measurableSet_gridMask_region M) (fun i j => ⟨_, gridMask_region_inter hN M i j⟩)
    (windowFamily_stable F M p)

theorem globalFamily_stable (F : SpatialFamily ν I) (hN : 0 < N)
    (M : ℕ) (S : Finset ↥(grid N K)) :
    StableMask (globalFamily F N M K).span ((gridMask N M K).region S) :=
  gridFamily_stable _ hN M S

theorem globalFamily_boundary (F : SpatialFamily ν I) (hN : 0 < N) (M K : ℕ) :
    StableMask (globalFamily F N M K).span (gridMask N M K).boundary := by
  simpa only [Mask.region_empty] using globalFamily_stable F hN M (∅ : Finset ↥(grid N K))

theorem span_le_globalFamily (F : SpatialFamily ν I) (N M K : ℕ) :
    F.span ≤ (globalFamily F N M K).span :=
  (span_le_windowFamily F N M K).trans ((windowFamily F N M K).span_le_masked _ _)

theorem globalFamily_vector_ae (F : SpatialFamily ν I) (N M K : ℕ) (i : I) :
    (((globalFamily F N M K).vector (none, none, i)).val : Space → ℝ) =ᵐ[ν] F.profile i :=
  F.vector_ae i

end Tiling

end UniqueCFT.Observation
end
