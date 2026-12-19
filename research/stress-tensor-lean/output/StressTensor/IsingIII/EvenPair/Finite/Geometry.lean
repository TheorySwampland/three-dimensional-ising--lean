module

public import StressTensor.IsingIII.EvenPair.Finite.Basic

/-! A relation with uniformly finite fibers can be avoided simultaneously
in the two orders, inside every product of nonempty open subsets. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {X : Type*} {bad : X → Set X} {D : ℕ}

theorem exists_good_pair (hf : ∀ x, (bad x).Finite ∧ (bad x).ncard ≤ D)
    {U V : Set X} (hU : U.Infinite) (hV : V.Infinite) :
    ∃ x ∈ U, ∃ y ∈ V, x ≠ y ∧ y ∉ bad x ∧ x ∉ bad y := by
  obtain ⟨s,hsu,hs,hn⟩ := hU.exists_subset_ncard_eq (D+1)
  obtain ⟨y,hy,hys⟩ := (hV.sdiff (hs.union (hs.biUnion fun x _ => (hf x).1))).nonempty
  have hns : ¬ s ⊆ bad y := by
    intro h
    have hle := (Set.ncard_le_ncard h (hf y).1).trans (hf y).2
    rw [hn] at hle
    exact Nat.not_succ_le_self D hle
  obtain ⟨x,hx,hb⟩ := Set.not_subset.mp hns
  refine ⟨x,hsu hx,y,hy,fun he => hys (.inl (he ▸ hx)),?_,hb⟩
  exact fun h => hys (.inr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,h⟩⟩))

/-- A closed condition on continuous off-diagonal data extends from the
pairs for which neither endpoint belongs to the other endpoint's exceptions. -/
theorem extend_pairs [TopologicalSpace X] [T1Space X] [∀ x : X, (𝓝[≠] x).NeBot]
    {E : Type*} [TopologicalSpace E] {f : X × X → E} {T : Set E}
    (hf : ∀ x, (bad x).Finite ∧ (bad x).ncard ≤ D)
    (hc : ContinuousOn f {p | p.1 ≠ p.2}) (ht : IsClosed T)
    (h : ∀ x y, x ≠ y → y ∉ bad x → x ∉ bad y → f (x,y) ∈ T)
    (x y : X) (hxy : x ≠ y) : f (x,y) ∈ T := by
  let A : Set (X × X) := {p | p.1 ≠ p.2 ∧ p.2 ∉ bad p.1 ∧ p.1 ∉ bad p.2}
  have hm : (x,y) ∈ closure A := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    rw [nhds_prod_eq] at hW
    obtain ⟨U,hU,V,hV,hsub⟩ := Filter.mem_prod_iff.mp hW
    obtain ⟨u,hu,v,hv,hg⟩ :=
      exists_good_pair hf (infinite_of_mem_nhds x hU) (infinite_of_mem_nhds y hV)
    exact ⟨(u,v), hsub ⟨hu,hv⟩, hg⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hsmall : A ⊆ {p : X × X | p.1 ≠ p.2} := fun _ hp => hp.1
  apply ht.mem_of_tendsto ((hc (x,y) hxy).mono hsmall).tendsto
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact h p.1 p.2 hp.1 hp.2.1 hp.2.2

#check @exists_good_pair
#print axioms exists_good_pair
#check @extend_pairs
#print axioms extend_pairs

end StressTensor.IsingIII.EvenPair.Finite
end
