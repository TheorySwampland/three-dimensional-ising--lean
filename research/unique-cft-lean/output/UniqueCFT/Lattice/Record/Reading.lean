module

public import UniqueCFT.Lattice.Record.Product
public import UniqueCFT.Entropy.Record.Measured

/-!
# The classical labels of one observed shell

The labels consist of a strip on the zero plane and one record on
each side of the plane. Their joint law with the small measured patch
is exactly the pushforward of the amplitude overlaps.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Classical

variable {n : ℕ} {k U S M E : Finset PlaneSite} {Z : Finset ↥(box n)}

def readPlane (n : ℕ) (E : Finset PlaneSite) (σ : BoxConfig n) : Pattern E :=
  readPattern E (planeBoxRead σ)

def readShell (E : Finset PlaneSite) (Z : Finset ↥(box n)) (σ : BoxConfig n) :
    Pattern E × Pattern Z × Pattern Z :=
  (readPlane n E σ, readPattern Z σ, readPattern Z (reverse n σ))

def shellSupport (hE : E ⊆ planeBox n) (Z : Finset ↥(box n)) : Finset ↥(box n) :=
  planeBlock hE ∪ Z ∪ Z.map (foldedBox n 0).flip.toEmbedding

theorem readPlane_local (hS : S ⊆ planeBox n) (s : Pattern S) :
    EventLocal (planeBlock hS) {σ | readPlane n S σ = s} := by
  change EventLocal _ (planeEvent n s)
  rw [planeEvent_eq hS]
  exact patternEvent_local _ _

theorem readShell_local (hE : E ⊆ planeBox n) (Z : Finset ↥(box n))
    (i : Pattern E × Pattern Z × Pattern Z) :
    EventLocal (shellSupport hE Z) {σ | readShell E Z σ = i} := by
  intro σ τ he
  have hx : readPlane n E σ = readPlane n E τ :=
    (readPlane_local hE (readPlane n E τ) σ τ
      (fun j hj => he j (Finset.mem_union_left _ (Finset.mem_union_left _ hj)))).mpr rfl
  have hy : readPattern Z σ = readPattern Z τ :=
    funext fun j => he _ (Finset.mem_union_left _ (Finset.mem_union_right _ j.prop))
  have hz : readPattern Z (reverse n σ) = readPattern Z (reverse n τ) :=
    funext fun j => he _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ j.prop))
  simp only [Set.mem_ofPred_eq, readShell, hx, hy, hz]

/-- The actual joint table of a plane record and the two reflected shells. -/
def readingTable (hk : k ⊆ planeBox n) (p : Pattern k) (E : Finset PlaneSite)
    (Z : Finset ↥(box n)) (s : Pattern S) (i : Pattern E × Pattern Z × Pattern Z) : ℝ :=
  boxProb hk p (planeEvent n s ∩ {σ | readShell E Z σ = i})

variable (hk : k ⊆ planeBox n) (p : Pattern k)

theorem readingTable_row (E : Finset PlaneSite) (Z : Finset ↥(box n)) (s : Pattern S) :
    ∑ i, readingTable hk p E Z s i = boxProb hk p (planeEvent n s) :=
  boxProb_fibers hk p (planeEvent n s) (readShell E Z)

theorem readingTable_column (S : Finset PlaneSite) (i : Pattern E × Pattern Z × Pattern Z) :
    ∑ s : Pattern S, readingTable hk p E Z s i =
      boxProb hk p {σ | readShell E Z σ = i} := by
  refine Eq.trans ?_ (boxProb_fibers hk p _ (readPlane n S))
  exact Finset.sum_congr rfl fun s _ => congrArg (boxProb hk p) (Set.inter_comm _ _)

theorem boxProb_labels_given {I J : Type*} [Fintype I] (A : Set (BoxConfig n))
    (r : BoxConfig n → I) (l : I → J) (j : J) :
    labelMass (fun i => boxProb hk p (A ∩ {σ | r σ = i})) l j =
      boxProb hk p (A ∩ {σ | l (r σ) = j}) := by
  rw [← boxProb_fibers hk p (A ∩ {σ | l (r σ) = j}) r]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i = j
  · rw [ite_eq_left h]
    apply congrArg (boxProb hk p)
    ext σ
    change (σ ∈ A ∧ r σ = i) ↔ ((σ ∈ A ∧ l (r σ) = j) ∧ r σ = i)
    exact ⟨fun hs => ⟨⟨hs.1, by rw [hs.2, h]⟩,hs.2⟩, fun hs => ⟨hs.1.1,hs.2⟩⟩
  · have he : (A ∩ {σ | l (r σ) = j}) ∩ {σ | r σ = i} = ∅ := by
      ext σ
      exact iff_false_intro fun hn => h ((congrArg l hn.2).symm.trans hn.1.2)
    rw [ite_eq_right h, he]
    simp [boxProb, weightSum]

theorem sum_pairedMass (U : Finset PlaneSite) (s : Pattern S)
    (i : Pattern M × Pattern Z × Pattern Z) :
    ∑ u : Pattern U, pairedMass hk p i.1 i.2.1 i.2.2 u s =
      readingTable hk p M Z s i := by
  rw [readingTable, ← boxProb_fibers hk p _ (readPlane n U)]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold pairedMass boxProb
  have he : pairedEvent p i.1 i.2.1 i.2.2 u s =
      planeEvent n p ∩ ((planeEvent n s ∩ {σ | readShell M Z σ = i}) ∩
        {σ | readPlane n U σ = u}) := by
    ext σ
    change (((σ ∈ planeEvent n p ∧ (σ ∈ planeEvent n u ∧ σ ∈ planeEvent n s) ∧
      σ ∈ planeEvent n i.1) ∧ σ ∈ patternEvent Z i.2.1) ∧ reverse n σ ∈ patternEvent Z i.2.2) ↔
      (σ ∈ planeEvent n p ∧ (σ ∈ planeEvent n s ∧ readShell M Z σ = i) ∧ σ ∈ planeEvent n u)
    have he' : readShell M Z σ = i ↔
        σ ∈ planeEvent n i.1 ∧ σ ∈ patternEvent Z i.2.1 ∧ reverse n σ ∈ patternEvent Z i.2.2 := by
      rw [Prod.ext_iff, Prod.ext_iff (x := (readShell M Z σ).2)]
      rfl
    rw [he']
    tauto
  rw [he]

theorem Layout.pairedWeight_eq (L : Layout n k U S M) (p : Pattern k)
    (hZ : Z ⊆ upper n) (s : Pattern S) (i : Pattern M × Pattern Z × Pattern Z) :
    pairedWeight (fun i : Pattern M × Pattern Z =>
      shellAmplitude L.pins p i.1 i.2 (U := U) (V := S)) s i = readingTable L.pins p M Z s i := by
  unfold pairedWeight
  simp only [L.shellAmplitude_mul p _ hZ]
  exact sum_pairedMass L.pins p U s i

theorem Layout.readingTable_labels (L : Layout n k U S M) (p : Pattern k)
    (hZ : Z ⊆ upper n) (he : E ⊆ M) (s : Pattern S) :
    readingTable L.pins p E Z s = labelMass
      (pairedWeight (fun i : Pattern M × Pattern Z =>
        shellAmplitude L.pins p i.1 i.2 (U := U) (V := S)) s)
      (pairedLabel (restrictPattern he)) := by
  funext j
  have h : pairedWeight (fun i : Pattern M × Pattern Z =>
      shellAmplitude L.pins p i.1 i.2 (U := U) (V := S)) s =
      readingTable L.pins p M Z s := funext fun i => L.pairedWeight_eq p hZ s i
  rw [h]
  exact (boxProb_labels_given L.pins p (planeEvent n s) (readShell M Z)
    (pairedLabel (restrictPattern he)) j).symm

end UniqueCFT.Record
end
