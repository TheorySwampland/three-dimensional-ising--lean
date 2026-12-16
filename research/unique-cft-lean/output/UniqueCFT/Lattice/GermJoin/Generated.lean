module

public import UniqueCFT.Lattice.GermJoin.Cover
public import UniqueCFT.Lattice.GermJoin.Separated
public import UniqueCFT.Lattice.GermJoin.Retreat
import Mathlib.Tactic.Linarith

/-! Generation by local readings off a finite-length seam. We first
close the gaps between a finite collection of tiles at fixed mesh.
We then approximate the given region by such collections. Each passage
to the closure takes place in the original real field L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer.Realization

open MeasureTheory Filter Metric Set Bornology Entropy.Kosaki Narrow.Germ Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U Γ : Set ℂ} {l : ℝ}

theorem germ_patches_le (r : Realization ν p a μ) (hj : SeparatedJoin μ) (m : FieldRecord)
    (hU : IsBounded U) (hl : 0 < l)
    (ht : ∀ i ∈ cells hU hl, localGerm (tile l 0 i) ≤ m.val) :
    germSpace μ (patches (cells hU hl) l 0) ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure := by
  let s := cells hU hl
  let δ (k : ℕ) := min (l / 4) (germWidth k)
  have hδ : IsVanishingMesh δ := by
    refine ⟨fun k => lt_min (by positivity) (germWidth_pos k), ?_⟩
    have hd := (tendsto_const_nhds (x := l / 4)).min germWidth_tendsto
    rwa [min_eq_right (show 0 ≤ l / 4 by positivity)] at hd
  have hs k : δ k < l / 2 := (min_le_left _ _).trans_lt (by linarith only [hl])
  have hc := patches_compact s l 0
  have h := r.germ_join_of_retreat (A := fun k => patches s l (δ k))
    hc.isBounded hc.isClosed (patches_frontier s (half_pos hl))
    (seams_cover hU hl) hδ (fun k => patches_subset _ _ (hδ.1 k).le)
    (fun _ => (patches_compact _ _ _).isClosed) (fun k => patches_frontier s (hs k))
    (fun k => patches_retreat hU hl (hs k))
  rw [← h]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun k => ?_)
    (isClosed_aestronglyMeasurable m.property)
  exact hj.patches_le m hl (hδ.1 k) s fun i hi =>
    (localGerm_mono (tile_subset (hδ.1 k).le l i)).trans (ht i hi)

private theorem exists_approximation (r : Realization ν p a μ)
    (hj : SeparatedJoin μ) (m : FieldRecord) (hU : IsBounded U)
    (hloc : ∀ x ∈ interior U \ Γ, ∃ d : ℝ, 0 < d ∧ localGerm (ball x d) ≤ m.val)
    (k : ℕ) :
    ∃ A : Set ℂ, A ⊆ closure U ∧ IsClosed A ∧ CurveCover (frontier A) ∧
      closure U \ A ⊆ thickening (germWidth k) (frontier U ∪ Γ) ∧
      germSpace μ A ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure := by
  let K := closure U \ thickening (germWidth k) (frontier U ∪ Γ)
  have hK : IsCompact K := hU.isCompact_closure.diff isOpen_thickening
  have hg : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ball x d ⊆ closure U ∧ localGerm (ball x d) ≤ m.val := by
    intro x hx
    have hi := inside_of_away (germWidth_pos k) hx
    obtain ⟨d, hd, hh⟩ := hloc x hi
    obtain ⟨t, ht, hu⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi.1)
    exact ⟨min d t, lt_min hd ht, (ball_subset_ball (min_le_right _ _)).trans
      (hu.trans subset_closure), (localGerm_mono (ball_subset_ball (min_le_left _ _))).trans hh⟩
  obtain ⟨l, hl, hc, hu, ht⟩ := exists_inner_tiles (P := fun V => localGerm V ≤ m.val) hK hg
  refine ⟨_, hu, (patches_compact _ _ _).isClosed, patches_frontier _ (half_pos hl), ?_,
    r.germ_patches_le hj m hK.isBounded hl ?_⟩
  · exact fun x hx => by_contra fun hn => hx.2 (hc ⟨hx.1, hn⟩)
  · intro i hi
    obtain ⟨V, hv, hm⟩ := ht i hi
    exact (localGerm_mono hv).trans hm

/-- Generation off a seam for bounded records, including nonclosed
and half-open regions. Boundary points need no local reading. -/
theorem germ_bounded_le (r : Realization ν p a μ) (hj : SeparatedJoin μ)
    (m : FieldRecord) (hU : IsBounded U) (hb : CurveCover (frontier U)) (hΓ : CurveCover Γ)
    (hloc : ∀ x ∈ interior U \ Γ, ∃ d : ℝ, 0 < d ∧ localGerm (ball x d) ≤ m.val) :
    germSpace μ U ≤ lpMeas ℝ ℝ m.val 2 μ.toMeasure := by
  choose A hsub hc hf ht ha using r.exists_approximation hj m hU hloc
  have h := r.germ_join_of_retreat hU.closure isClosed_closure
    (hb.mono frontier_closure_subset) (hb.union hΓ)
    (show IsVanishingMesh germWidth from ⟨germWidth_pos, germWidth_tendsto⟩) hsub hc hf ht
  refine le_trans (b := germSpace μ (closure U))
    (lpMeas_mono _ (localGerm_mono subset_closure)) ?_
  rw [← h]
  exact Submodule.topologicalClosure_minimal _ (iSup_le ha)
    (isClosed_aestronglyMeasurable m.property)

end UniqueCFT.Transfer.Realization
end
