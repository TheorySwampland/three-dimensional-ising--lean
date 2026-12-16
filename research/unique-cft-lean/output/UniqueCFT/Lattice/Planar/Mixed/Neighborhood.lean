module

public import UniqueCFT.Lattice.Planar.Mixed.Distance
import Mathlib.Tactic.Linarith

/-! All sufficiently thin positive distance layers on the right lie
in any prescribed open neighborhood of the common interface. This
also holds when one of the two sides is unbounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Metric Bornology Filter
open scoped Topology

variable {U V W G : Set ℂ} {s t : ℝ} {c : ℂ → ℝ}

theorem interface_compact (hb : IsBounded U ∨ IsBounded V) :
    IsCompact (closure U ∩ closure V) := by
  rcases hb with hb|hb
  · exact hb.isCompact_closure.inter_right isClosed_closure
  exact hb.isCompact_closure.inter_left isClosed_closure

theorem thin_covered (hn : U.Nonempty) (hb : IsBounded U ∨ IsBounded V)
    (ho : IsOpen G) (hs : closure U ∩ closure V ⊆ G) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ V, infDist z U ≤ t → z ∈ G := by
  rcases hb with hb|hb
  · have hi : closure U ⊆ G ∪ (closure V)ᶜ := by
      intro z hz
      by_cases hv : z ∈ closure V
      · exact .inl (hs ⟨hz,hv⟩)
      exact .inr hv
    obtain ⟨r,hr,hu⟩ := hb.isCompact_closure.exists_thickening_subset_open
      (ho.union isClosed_closure.isOpen_compl) hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht z hz hd
    have hm : z ∈ thickening r (closure U) := by
      rw [mem_thickening_iff_infDist_lt hn.closure,infDist_closure]
      exact hd.trans_lt ht
    exact (hu hm).resolve_right (fun hh => hh (subset_closure hz))
  by_cases he : (closure V \ G).Nonempty
  · obtain ⟨z,hz,hm⟩ := (hb.isCompact_closure.diff ho).exists_isMinOn he
      (continuous_infDist_pt U).continuousOn
    have hp : 0 < infDist z U :=
      (infDist_pos_iff_notMem_closure hn).mp (fun hu => hz.2 (hs ⟨hu,hz.1⟩))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t ht w hw hd
    by_contra hh
    exact (hd.trans_lt ht).not_ge (hm ⟨subset_closure hw,hh⟩)
  exact .of_forall fun _ z hz _ => by_contra fun hh => he ⟨z,subset_closure hz,hh⟩

theorem same_on_thin (ht : 0 < t) (hc : ∀ z, c z ≤ 1)
    (hi : ∀ z ∈ V, infDist z U ≤ t → c z = 1) :
    grow U V (fun z => t*c z) = grow U V (fun _ => t) ∧
    rest U V (fun z => t*c z) = rest U V (fun _ => t) := by
  have hm : (fun z => t*c z) ≤ fun _ => t := fun z => mul_le_of_le_one_right ht.le (hc z)
  constructor
  · apply Subset.antisymm (grow_mono _ _ hm)
    rintro z (hz|⟨hz,hh⟩)
    · exact .inl hz
    exact .inr ⟨hz,by dsimp only; rw [hi z hz hh.le,mul_one]; exact hh⟩
  refine Subset.antisymm ?_ (rest_anti _ _ hm)
  rintro z ⟨hz,hh⟩
  refine ⟨hz,lt_of_not_ge fun h => ?_⟩
  dsimp only at hh
  rw [hi z hz h,mul_one] at hh
  exact hh.not_ge h

end UniqueCFT.Entropy.Planar.PlanePartition
end
