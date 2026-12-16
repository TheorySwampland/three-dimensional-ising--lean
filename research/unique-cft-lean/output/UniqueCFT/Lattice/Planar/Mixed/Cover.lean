module

public import UniqueCFT.Lattice.Planar.Mixed.Cutoff

/-! A finite sequence of local changes covers a compact interface.
At the finitely many marked points the old shape is kept unchanged
until its own step. The remaining compact part is covered by ordinary
patches that admit any preceding smooth perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition.Cutoff

open Set Metric Filter
open scoped Topology

variable {P : Cutoff → Cutoff → Prop} {F G : Finset ℂ} {K : Set ℂ}

def Path (P : Cutoff → Cutoff → Prop) :=
  Relation.ReflTransGen (fun c d : Cutoff => c.val ≤ d.val ∧ P c d) 0

def First (P : Cutoff → Cutoff → Prop) (q : ℂ) : Prop :=
  ∀ c : Cutoff, (∀ᶠ z in 𝓝 q, c.val z = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (hr : 0 < r), r < ε ∧ P c (c.add q hr)

def Ordinary (P : Cutoff → Cutoff → Prop) (q : ℂ) : Prop :=
  ∃ (r : ℝ) (hr : 0 < r), ∀ c : Cutoff, P c (c.add q hr)

theorem Path.next {c : Cutoff} (hc : Path P c) {q : ℂ} {r : ℝ} {hr : 0 < r}
    (h : P c (c.add q hr)) : Path P (c.add q hr) :=
  Relation.ReflTransGen.tail hc ⟨c.le_add _ _,h⟩

theorem marked (hp : ∀ q ∈ F, First P q) (hd : Disjoint F G) :
    ∃ c : Cutoff, Path P c ∧ (F : Set ℂ) ⊆ c.plateau ∧
      ∀ q ∈ G, ∀ᶠ z in 𝓝 q, c.val z = 0 := by
  classical
  induction F using Finset.induction_on generalizing G with
  | empty =>
    exact ⟨0,Relation.ReflTransGen.refl,by simp,fun _ _ => .of_forall fun _ => rfl⟩
  | @insert q F hq ih =>
    obtain ⟨hq',hd'⟩ := Finset.disjoint_insert_left.mp hd
    obtain ⟨c,hc,hF,hG⟩ := ih (G := insert q G)
      (fun z hz => hp z (Finset.mem_insert_of_mem hz))
      (Finset.disjoint_insert_right.mpr ⟨hq,hd'⟩)
    obtain ⟨ε,hε,he⟩ := isOpen_iff.mp G.finite_toSet.isClosed.isOpen_compl q hq'
    obtain ⟨r,hr,hr',hk⟩ := hp q (Finset.mem_insert_self _ _) c
      (hG q (Finset.mem_insert_self _ _)) ε hε
    refine ⟨c.add q hr,hc.next hk,?_,?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset (c.ball_plateau q hr (mem_ball_self (half_pos hr)))
        (hF.trans (plateau_mono (c.le_add q hr)))
    intro w hw
    have hh : r < dist w q := hr'.trans_le (le_of_not_gt fun h => he (mem_ball.mpr h) hw)
    filter_upwards [hG w (Finset.mem_insert_of_mem hw),
      (continuous_id.dist (continuous_const (y := q))).continuousAt.eventually
        (lt_mem_nhds hh)] with z hz hz'
    exact (c.add_outside hr (le_of_lt hz')).trans hz

theorem extend {ι : Type*} {q : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp : ∀ i, ∀ c : Cutoff, P c (c.add (q i) (hr i))) {c : Cutoff} (hc : Path P c)
    (s : Finset ι) : ∃ d : Cutoff, Path P d ∧ c.plateau ⊆ d.plateau ∧
      (⋃ i ∈ s, ball (q i) (r i/2)) ⊆ d.plateau := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c,hc,Subset.rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d,hd,hi,hs⟩ := ih
    have hu := plateau_mono (d.le_add (q i) (hr i))
    refine ⟨d.add (q i) (hr i),hd.next (hp i d),hi.trans hu,?_⟩
    intro z hz
    obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp hz
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact d.ball_plateau _ _ hh
    exact hu (hs (mem_iUnion₂.mpr ⟨j,hj,hh⟩))

theorem cover (hk : IsCompact K) (hf : ∀ q ∈ F, First P q)
    (hp : ∀ q ∈ K, q ∉ F → Ordinary P q) : ∃ c : Cutoff, Path P c ∧ K ⊆ c.plateau := by
  obtain ⟨c,hc,hF,_⟩ := marked hf (G := ∅) (by simp)
  let A := K \ c.plateau
  have ha : IsCompact A := hk.diff isOpen_interior
  choose r hr h using fun q : A => hp q q.property.1 (fun he => q.property.2 (hF he))
  let O := fun q : A => ball q.val (r q/2)
  have hi : A ⊆ ⋃ q, O q :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩
  obtain ⟨s,hs⟩ := ha.elim_finite_subcover O (fun _ => isOpen_ball) hi
  obtain ⟨d,hd,hcd,he⟩ := extend (q := fun q : A => q.val) hr h hc s
  exact ⟨d,hd,fun z hz => by
    by_cases hm : z ∈ c.plateau
    · exact hcd hm
    exact he (hs ⟨hz,hm⟩)⟩

end UniqueCFT.Entropy.Planar.PlanePartition.Cutoff
end
