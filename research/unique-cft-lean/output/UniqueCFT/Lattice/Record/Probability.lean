module

public import UniqueCFT.Lattice.Record.Screen
public import UniqueCFT.Entropy.Record.Mixture

/-!
# The joint law of the middle and upper records

All marginalizations are finite sums in the original Gibbs box. The
probability of a label is the sum over full records mapped to it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Classical

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z Y : Finset ↥(box n)}
    (hk : k ⊆ planeBox n) (p : Pattern k)

/-- Probability on all box spins after fixing the indicated plane pattern. -/
def boxProb (hk : k ⊆ planeBox n) (p : Pattern k) (A : Set (BoxConfig n)) : ℝ :=
  weightSum (boxWeight n) (planeEvent n p ∩ A) / planePinnedPartition hk p

private theorem pinnedProb_weight {A : Type*} [Fintype A] (J : A → A → ℝ)
    (S : Finset A) (w : Pattern S) (H : Set (A → Bool)) :
    pinnedProb J 0 S w H =
      weightSum (DSS.mass J 0) (patternEvent S w ∩ H) / weightSum (DSS.mass J 0) (patternEvent S w) :=
  by simp only [pinnedProb, weightSum, Set.mem_inter_iff]

theorem boxProb_pinned (A : Set (BoxConfig n)) :
    boxProb hk p A =
      pinnedProb (boxJ n) 0 (planeBlock hk) (planeBlockPattern hk p) A := by
  have hd : planePinnedPartition hk p = weightSum (boxWeight n) (planeEvent n p) := by
    unfold planePinnedPartition planeBoxEventWeight weightSum
    refine Finset.sum_congr (univ_eq _ _) ?_
    intro σ _
    have he : σ ∈ planeEvent n p ↔ planeBoxRead σ ∈ cylinder p := Iff.rfl
    by_cases h : σ ∈ planeEvent n p
    · erw [ite_eq_left (he.mp h), ite_eq_left h]
      exact freeBoxWeight_mass σ
    · erw [ite_eq_right (mt he.mpr h), ite_eq_right h]
  rw [boxProb, hd, planeEvent_eq hk]
  have h := pinnedProb_weight (boxJ n) (planeBlock hk) (planeBlockPattern hk p) A
  rw [weightSum_congr _ (inferInstance : Fintype (BoxConfig n))] at h
  exact h.symm

theorem boxProb_univ : boxProb hk p Set.univ = 1 := by
  rw [boxProb_pinned]
  exact pinnedProb_univ _ _ _ _

theorem boxProb_nonneg (A : Set (BoxConfig n)) : 0 ≤ boxProb hk p A := by
  rw [boxProb_pinned]
  exact pinnedProb_nonneg _ _ _ _ _

theorem boxProb_fibers {I : Type*} [Fintype I] (A : Set (BoxConfig n)) (r : BoxConfig n → I) :
    ∑ i, boxProb hk p (A ∩ {σ | r σ = i}) = boxProb hk p A := by
  simp only [boxProb, ← Finset.sum_div, ← Set.inter_assoc, sum_weightSum_fiber]

theorem boxProb_labels {I J : Type*} [Fintype I] (r : BoxConfig n → I) (l : I → J) (j : J) :
    labelMass (fun i => boxProb hk p {σ | r σ = i}) l j =
      boxProb hk p {σ | l (r σ) = j} := by
  rw [← boxProb_fibers hk p {σ | l (r σ) = j} r]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i = j
  · rw [ite_eq_left h]
    apply congrArg (boxProb hk p)
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hi => ⟨by rw [hi, h], hi⟩, And.right⟩
  · have he : {σ : BoxConfig n | l (r σ) = j} ∩ {σ | r σ = i} = ∅ := by
      ext σ
      exact iff_false_intro fun hn => h ((congrArg l hn.2).symm.trans hn.1)
    rw [ite_eq_right h, he]
    simp [boxProb, weightSum]

def endpoints (n : ℕ) (u : Pattern U) (v : Pattern V) : Set (BoxConfig n) :=
  planeEvent n u ∩ planeEvent n v

theorem boxProb_endpoints (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    boxProb hk p (endpoints n u v ∩ planeEvent n m) = planePinnedTable hk p u v m :=
  (planePinnedTable_weightSum hk p u v m).symm

theorem boxProb_shell (u : Pattern U) (v : Pattern V) (m : Pattern M) (z : Pattern Z) :
    boxProb hk p ((patternEvent Z z ∩ endpoints n u v) ∩ planeEvent n m) =
      shellMass hk p m z u v := by
  unfold boxProb shellMass
  have he : planeEvent n p ∩ ((patternEvent Z z ∩ endpoints n u v) ∩ planeEvent n m) =
      fullEvent n p u v m ∩ patternEvent Z z := by
    ext σ
    simp only [Set.mem_inter_iff, fullEvent, endpoints]
    tauto
  rw [he]

/-- The marginal accessed by the shell comparison, before projecting
to the smaller left and right labels. -/
def recordMass (hk : k ⊆ planeBox n) (p : Pattern k) (i : Pattern M × Pattern Z) : ℝ :=
  boxProb hk p (patternEvent Z i.2 ∩ planeEvent n i.1)

theorem sum_recordMass (M : Finset PlaneSite) (Z : Finset ↥(box n)) :
    ∑ i : Pattern M × Pattern Z, recordMass hk p i = 1 := by
  let r (σ : BoxConfig n) := (readPattern M (planeBoxRead σ), readPattern Z σ)
  have h := boxProb_fibers hk p Set.univ r
  rw [boxProb_univ] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [recordMass, Set.univ_inter]
  apply congrArg (boxProb hk p)
  ext σ
  change (σ ∈ patternEvent Z i.2 ∧ σ ∈ planeEvent n i.1) ↔ r σ = i
  rw [Prod.ext_iff, and_comm]
  rfl

theorem sum_recordMass_shell (Z : Finset ↥(box n)) (m : Pattern M) :
    ∑ z : Pattern Z, recordMass hk p (m, z) = boxProb hk p (planeEvent n m) := by
  refine Eq.trans ?_ (boxProb_fibers hk p (planeEvent n m) (readPattern Z))
  exact Finset.sum_congr rfl fun z _ => congrArg (boxProb hk p) (Set.inter_comm _ _)

theorem sum_shellMass_endpoints (U V : Finset PlaneSite) (m : Pattern M) (z : Pattern Z) :
    ∑ u : Pattern U, ∑ v : Pattern V, shellMass hk p m z u v = recordMass hk p (m,z) := by
  let r (σ : BoxConfig n) := (readPattern U (planeBoxRead σ), readPattern V (planeBoxRead σ))
  rw [recordMass, ← boxProb_fibers hk p _ r, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← boxProb_shell]
  apply congrArg (boxProb hk p)
  have he : {σ | r σ = (u, v)} = endpoints n u v := by
    ext σ
    rw [Set.mem_ofPred_eq, Prod.ext_iff]
    rfl
  rw [he]
  ext σ
  simp only [Set.mem_inter_iff]
  tauto

theorem Layout.recordMass_pos (L : Layout n k U V M) (p : Pattern k)
    (hZ : Z ⊆ upper n) (i : Pattern M × Pattern Z) : 0 < recordMass L.pins p i := by
  rcases i with ⟨m, z⟩
  rw [← sum_shellMass_endpoints _ _ U V]
  exact Finset.sum_pos (fun u _ => Finset.sum_pos
    (fun v _ => L.shellMass_pos p m hZ z u v) Finset.univ_nonempty) Finset.univ_nonempty

theorem recordMass_label {A : Type*} (l : Pattern M × Pattern Z → A) (a : A) :
    labelMass (recordMass hk p) l a =
      boxProb hk p {σ | l (readPattern M (planeBoxRead σ), readPattern Z σ) = a} := by
  let r (σ : BoxConfig n) := (readPattern M (planeBoxRead σ), readPattern Z σ)
  have he : recordMass hk p = (fun i : Pattern M × Pattern Z => boxProb hk p {σ | r σ = i}) := by
    funext i
    apply congrArg (boxProb hk p)
    ext σ
    change (σ ∈ patternEvent Z i.2 ∧ σ ∈ planeEvent n i.1) ↔ r σ = i
    rw [Prod.ext_iff, and_comm]
    rfl
  rw [he]
  exact boxProb_labels hk p r l a

end UniqueCFT.Record
end
