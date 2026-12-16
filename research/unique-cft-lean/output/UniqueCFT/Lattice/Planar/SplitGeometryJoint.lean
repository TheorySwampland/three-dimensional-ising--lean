module

public import UniqueCFT.Lattice.Planar.SplitGeometry
public import UniqueCFT.Lattice.GermJoin.Split
import UniqueCFT.Entropy.Transfer.GermClosure
import Mathlib.Topology.Connected.Clopen

/-!
# The common buffer of the two inner updates

The annular update leaves the closed inner window untouched. Splitting
the remaining record at the outer core identifies it with the far
exterior and the inner ring, modulo null sets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitGeometry

open Set Metric Coupling Narrow
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {U V : Set ℂ}

private theorem cover_difference {A B : Set ℂ} (ha : CurveCover (frontier A))
    (hb : CurveCover (frontier B)) : CurveCover (frontier (A \ closure B)) := by
  have hc : frontier (closure B)ᶜ ⊆ frontier B := by
    rw [frontier_compl]
    exact frontier_closure_subset
  exact (ha.union hb).mono ((frontier_inter_subset A (closure B)ᶜ).trans
    (union_subset_union inter_subset_left (inter_subset_right.trans hc)))

theorem nonempty (hne : U.Nonempty) (h : TypeI.Inside U V) (ho : IsOpen V) :
    Nonempty (SplitGeometry U V) := by
  have hv := hne.mono h.subset
  obtain ⟨i,hi,hi'⟩ := Patch.covers_compact ho hv h.sub h.compact
  obtain ⟨k,hk,hk'⟩ := Patch.covers_compact ho hv hi i.compact_window
  have hn : (k.core \ closure i.window).Nonempty := by
    by_contra he
    have heq : closure i.window = k.core := Subset.antisymm hk' fun z hz =>
      by_contra fun hn => he ⟨z,hz,hn⟩
    have hc : IsClopen (closure i.window) := ⟨isClosed_closure,heq.symm ▸ k.open_core⟩
    exact i.compact_window.ne_univ (hc.eq_univ (heq.symm ▸ k.nonempty))
  have hb : closure (k.core \ closure i.window) ⊆ k.window \ closure i.core := by
    have hx : closure (k.core \ closure i.window) ⊆ i.windowᶜ :=
      closure_minimal (fun _ hy h' => hy.2 (subset_closure h')) i.open_window.isClosed_compl
    exact fun _ hy => ⟨k.buffer (closure_mono sdiff_subset hy),fun h' => hx hy (i.buffer h')⟩
  let j : Patch := {
    core := k.core \ closure i.window
    window := k.window \ closure i.core
    nonempty := hn
    open_core := k.open_core.sdiff isClosed_closure
    open_window := k.open_window.sdiff isClosed_closure
    bounded := k.bounded.subset sdiff_subset
    buffer := hb
    core_cover := cover_difference k.core_cover i.window_cover
    window_cover := cover_difference k.window_cover i.core_cover }
  exact ⟨⟨i,j,k,hi',hk',hk,rfl,rfl⟩⟩

variable (I : SplitGeometry U V)

theorem separated :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ I.i.ring, ∀ y ∈ I.k.coreᶜ, d ≤ dist z y := by
  obtain ⟨d,hd,h⟩ := I.i.compact_window.exists_thickening_subset_open I.k.open_core I.middle
  refine ⟨d,hd,fun z hz y hy => le_of_not_gt fun he => hy (h ?_)⟩
  exact mem_thickening_iff.mpr ⟨z,subset_closure hz.1,by rwa [dist_comm]⟩

private theorem near_record :
    (I.i.core ∪ I.j.core)ᶜ ∩ I.k.core ⊆ closure I.i.ring := by
  rintro z ⟨hz,hk⟩
  have hn : z ∉ I.i.core := fun h => hz (.inl h)
  have hw : z ∈ closure I.i.window := by
    by_contra hh
    exact hz (.inr (I.core.symm ▸ (show z ∈ I.k.core \ closure I.i.window from ⟨hk,hh⟩)))
  by_cases hi : z ∈ I.i.window
  · exact subset_closure ⟨hi,hn⟩
  have hu : I.i.window ⊆ I.i.core ∪ I.i.ring := fun x hx => by
    by_cases h : x ∈ I.i.core
    · exact .inl h
    exact .inr ⟨hx,h⟩
  have he := closure_mono hu hw
  rw [closure_union] at he
  exact he.resolve_left fun h => hi (I.i.buffer h)

theorem joint {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) :
    JointEvents μ.toMeasure (localGerm (I.i.core ∪ I.j.core)ᶜ)
      (localGerm I.k.coreᶜ) (localGerm I.i.ring) := by
  have hc : CurveCover (frontier (I.i.core ∪ I.j.core)ᶜ) := by
    rw [frontier_compl]
    exact (I.i.core_cover.union I.j.core_cover).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
  exact ((locallyGenerated (ν := ν) hμ).split hc I.k.core_cover).mono
    (localGerm_mono fun _ hx => hx.2)
    ((localGerm_mono I.near_record).trans_eq (localGerm_closure _))

end UniqueCFT.Entropy.Planar.SplitGeometry
end
