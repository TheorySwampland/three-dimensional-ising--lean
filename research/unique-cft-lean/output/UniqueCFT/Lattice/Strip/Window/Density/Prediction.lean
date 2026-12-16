module

public import UniqueCFT.Lattice.Strip.Window.Density.Expansion
public import UniqueCFT.Lattice.Strip.Window.Density.Moment
public import UniqueCFT.Lattice.Strip.Window.Density.Independent

/-! The conditional Gram entry converges first as a prediction from both
rings in one sample. Uniform likelihood bounds then give a vector on the
independent product of the two plane Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u v : Planar.Patch)
    (hd : Disjoint (closure u.window) (closure v.window))
    {V : ℕ → Finset PlaneSite} (hv : ∀ n, u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)

open UniqueCFT.Transfer (germSpace bulkMap)
open Fiber


abbrev Rings (n : ℕ) := u.ringSites r.limit.1 n ∪ v.ringSites r.limit.1 n

theorem ring_limit :
    Germ.Limit r.measure (limit_law μ) (germSpace μ (u.ring ∪ v.ring)) (Rings r u v) := by
  have hc : Narrow.CurveCover (frontier (u.ring ∪ v.ring)) :=
    (u.ring_cover.union v.ring_cover).mono ((frontier_union_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
  apply Germ.limit_of_spin r
  exact germ_of_region r ((u.bounded.subset u.ring_inside).union
    (v.bounded.subset v.ring_inside)) hc (fun _ _ => .of_forall fun n i _ => by
      rw [Rings, Finset.mem_union, u.mem_ringSites, v.mem_ringSites, Set.mem_union])

namespace Term

variable {r u v hd hv} (s t : Term r u v hd hv)

def cross (n : ℕ) :=
  Single.observe r n (Rest r u v hd hv n) (fun z => s.h.finite n z * t.h.finite n z)

def mean (n : ℕ) := (buffers r u v hd hv n).moment ν (s.h.finite n) (t.h.finite n)

theorem mean_bound (n : ℕ) (w : (buffers r u v hd hv n).Boundary) :
    |mean s t n w| ≤ 1 :=
  (buffers r u v hd hv n).moment_bound ν (s.h.bound n) (t.h.bound n) w

theorem mean_sample :
    ∃ g ∈ germSpace μ (u.ring ∪ v.ring),
      TendstoInMeasure (law μ) (fun n ω =>
        mean s t n (readPattern (u.ringSites r.limit.1 n) (sample r n ω),
          readPattern (v.ringSites r.limit.1 n) (sample r n ω))) atTop (g ∘ Prod.fst) := by
  let f := s.h.scalar.mul t.h.scalar
  have ht : Tendsto (cross s t) atTop (𝓝 (bulkMap μ f.vector)) :=
    f.strong (fun n => Single.observe_ae r n _ _)
  let P := germSpace μ (u.ring ∪ v.ring)
  let M n := recordSpace (law μ) (Germ.measurable_read r.measure (Rings r u v) n)
  have hu : Tendsto (fun n => (M n).starProjection (cross s t n)) atTop
      (𝓝 (bulkMap μ (P.starProjection f.vector))) := ring_limit r u v ht
  refine ⟨_, P.starProjection_apply_mem f.vector,
    ((tendstoInMeasure_of_tendsto_Lp hu).congr_left ?_).congr_right
      (Lp.coeFn_compMeasurePreserving _ (limit_law μ))⟩
  intro n
  exact (buffers r u v hd hv n).moment_projection ν (sample_law r n)
    (s.h.finite n) (t.h.finite n) (Single.observe_ae r n _ _)

theorem mean_independent :
    ∃ G : Germ.Plane μ, TendstoInMeasure ((law μ).prod (law μ)) (fun n z =>
      mean s t n (readPattern (u.ringSites r.limit.1 n) (sample r n z.1),
        readPattern (v.ringSites r.limit.1 n) (sample r n z.2))) atTop
      (Germ.embed (limit_law μ) (germSpace μ Set.univ) G) := by
  obtain ⟨g, hg, ht⟩ := s.mean_sample t
  exact independent r u v hd (mean s t) ⟨1, mean_bound s t⟩ hg ht

end Term

end Density


end UniqueCFT.StripWindow
end
