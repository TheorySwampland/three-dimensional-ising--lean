module

public import UniqueCFT.Lattice.Record.Reflection
public import UniqueCFT.Lattice.PlaneBlock
public import UniqueCFT.Lattice.PlaneJoint

/-!
# Plane records in a pinned free cube

The two quantum endpoints and the unobserved middle exhaust the
unfixed sites of the zero-time plane. The four records, including the
pin pattern, therefore fix the entire separator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy
open scoped Classical

/-- A disjoint layout on the time slice of a finite cube. -/
structure Layout (n : ℕ) (k U V M : Finset PlaneSite) : Prop where
  pins : k ⊆ planeBox n
  left : U ⊆ planeBox n \ k
  right : V ⊆ planeBox n \ k
  disjoint : Disjoint U V
  middle : (planeBox n \ k) \ (U ∪ V) = M

variable {n : ℕ} {k U V M s : Finset PlaneSite}

/-- A prescribed plane pattern, viewed as an event in the full box. -/
def planeEvent (n : ℕ) (x : Pattern s) : Set (BoxConfig n) :=
  {σ | planeBoxRead σ ∈ cylinder x}

theorem planeEvent_eq (hs : s ⊆ planeBox n) (x : Pattern s) :
    planeEvent n x = patternEvent (planeBlock hs) (planeBlockPattern hs x) := by
  ext σ
  exact (planeBlockPattern_iff hs σ x).symm

theorem planeEvent_iff (hs : s ⊆ planeBox n) (x : Pattern s) (σ : BoxConfig n) :
    σ ∈ planeEvent n x ↔ ∀ i : ↥s, σ (planeBlockSite hs i) = x i := by
  change readPattern s (planeBoxRead σ) = x ↔ _
  rw [funext_iff]
  exact forall_congr' fun i => by rw [readPattern, planeBoxRead_of_mem σ (hs i.prop)]; rfl

theorem planeBlockSite_mem (hs : s ⊆ planeBox n) (i : ↥s) :
    planeBlockSite hs i ∈ plane n :=
  Grid.foldedBox_mem_plane.mpr rfl

theorem planeEvent_local (hs : s ⊆ planeBox n) (x : Pattern s) :
    EventLocal (plane n) (planeEvent n x) := by
  intro σ τ he
  simp only [planeEvent_iff hs]
  exact forall_congr' fun i => by rw [he _ (planeBlockSite_mem hs i)]

theorem planeEvent_agree (hs : s ⊆ planeBox n) {x : Pattern s} {σ τ : BoxConfig n}
    (hσ : σ ∈ planeEvent n x) (hτ : τ ∈ planeEvent n x) (i : ↥s) :
    σ (planeBlockSite hs i) = τ (planeBlockSite hs i) :=
  ((planeEvent_iff hs _ _).mp hσ i).trans ((planeEvent_iff hs _ _).mp hτ i).symm

/-- Full plane record including the initial pins. -/
def fullEvent (n : ℕ) (p : Pattern k) (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    Set (BoxConfig n) :=
  planeEvent n p ∩ ((planeEvent n u ∩ planeEvent n v) ∩ planeEvent n m)

theorem univ_eq {Ω : Type*} (a b : Fintype Ω) :
    @Finset.univ Ω a = @Finset.univ Ω b := by rw [Subsingleton.elim a b]

theorem planePinnedTable_weightSum (hk : k ⊆ planeBox n) (p : Pattern k)
    (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    planePinnedTable hk p u v m =
      weightSum (boxWeight n) (fullEvent n p u v m) / planePinnedPartition hk p := by
  unfold planePinnedTable planeBoxEventWeight weightSum
  congr 1
  refine Finset.sum_congr (univ_eq _ _) ?_
  intro σ _
  have he : σ ∈ fullEvent n p u v m ↔ planeBoxRead σ ∈
      cylinder p ∩ ((cylinder u ∩ cylinder v) ∩ cylinder m) := Iff.rfl
  by_cases h : σ ∈ fullEvent n p u v m
  · erw [ite_eq_left (he.mp h), ite_eq_left h]
    exact freeBoxWeight_mass σ
  · erw [ite_eq_right (mt he.mpr h), ite_eq_right h]

namespace Layout

variable (L : Layout n k U V M)
include L

theorem left_sub : U ⊆ planeBox n := L.left.trans Finset.sdiff_subset
theorem right_sub : V ⊆ planeBox n := L.right.trans Finset.sdiff_subset
theorem middle_sub : M ⊆ planeBox n := by
  rw [← L.middle]
  exact Finset.sdiff_subset.trans Finset.sdiff_subset

theorem table_pos (p : Pattern k) (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    0 < planePinnedTable L.pins p u v m := by
  refine planePinnedTable_pos L.pins p L.left_sub L.right_sub L.middle_sub ?_ ?_ ?_ L.disjoint ?_ ?_ u v m
  all_goals
    apply Finset.disjoint_left.mpr
    intro i hi hi'
  · exact (Finset.mem_sdiff.mp (L.left hi')).2 hi
  · exact (Finset.mem_sdiff.mp (L.right hi')).2 hi
  · rw [← L.middle] at hi'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2 hi
  · rw [← L.middle] at hi'
    exact (Finset.mem_sdiff.mp hi').2 (Finset.mem_union_left _ hi)
  · rw [← L.middle] at hi'
    exact (Finset.mem_sdiff.mp hi').2 (Finset.mem_union_right _ hi)

theorem covers {i : PlaneSite} (hi : i ∈ planeBox n) :
    i ∈ k ∨ i ∈ U ∨ i ∈ V ∨ i ∈ M := by
  rw [← L.middle]
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem fixed (p : Pattern k) (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    FixedOn (plane n) (fullEvent n p u v m) := by
  constructor
  · intro σ τ he
    simp only [fullEvent, Set.mem_inter_iff, planeEvent_local L.pins p σ τ he,
      planeEvent_local L.left_sub u σ τ he, planeEvent_local L.right_sub v σ τ he,
      planeEvent_local L.middle_sub m σ τ he]
  intro σ hσ τ hτ i hi
  let j : PlaneSite := ![i.val 1, i.val 2]
  have hij : planeEmbed j = i.val := by
    have h₀ := Grid.foldedBox_mem_plane.mp hi
    funext l
    fin_cases l
    · exact h₀.symm
    · rfl
    · rfl
  have hj : j ∈ planeBox n := mem_planeBox.mpr (hij.symm ▸ i.property)
  have he (s : Finset PlaneSite) (hs : s ⊆ planeBox n) (x : Pattern s)
      (hu : σ ∈ planeEvent n x) (hv : τ ∈ planeEvent n x) (h : j ∈ s) : σ i = τ i := by
    have he' : planeBlockSite hs ⟨j, h⟩ = i := Subtype.ext hij
    rw [← he']
    exact planeEvent_agree hs hu hv _
  rcases L.covers hj with h | h | h | h
  · exact he _ L.pins p hσ.1 hτ.1 h
  · exact he _ L.left_sub u hσ.2.1.1 hτ.2.1.1 h
  · exact he _ L.right_sub v hσ.2.1.2 hτ.2.1.2 h
  · exact he _ L.middle_sub m hσ.2.2 hτ.2.2 h

end Layout
end UniqueCFT.Record
end
