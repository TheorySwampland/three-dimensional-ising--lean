module

public import NonGaussianQFT.Current.Connectivity

/-! Breadth-first exploration stopped on first contact with a target. The
inspected edges determine the exploration, including whether it hit the target. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V]
variable (g : Graph V E) {U W : Finset E} {a x : V} {T : Finset V}

/-- The vertices reached from the root in at most the given number of steps. -/
def exploreLayer (U : Finset E) (a : V) : ℕ → Finset V
  | 0 => {a}
  | n + 1 =>
    let S := exploreLayer U a n
    Finset.univ.filter fun y => y ∈ S ∨ ∃ e ∈ U,
      (g.left e ∈ S ∨ g.right e ∈ S) ∧ (g.left e = y ∨ g.right e = y)

theorem mem_exploreLayer_succ {n : ℕ} :
    x ∈ g.exploreLayer U a (n + 1) ↔ x ∈ g.exploreLayer U a n ∨ ∃ e ∈ U,
      (g.left e ∈ g.exploreLayer U a n ∨ g.right e ∈ g.exploreLayer U a n) ∧
      (g.left e = x ∨ g.right e = x) := by
  simp only [exploreLayer, Finset.mem_filter, Finset.mem_univ, true_and]

theorem exploreLayer_mono (U : Finset E) (a : V) : Monotone (g.exploreLayer U a) :=
  monotone_nat_of_le_succ fun _ _ hx => g.mem_exploreLayer_succ.mpr (Or.inl hx)

variable [Fintype E]

/-- Every vertex in the component is reached at some finite step. -/
theorem mem_cluster_iff_exploreLayer :
    x ∈ g.cluster U a ↔ ∃ n, x ∈ g.exploreLayer U a n := by
  constructor
  · let S := Finset.univ.filter fun y => ∃ n, y ∈ g.exploreLayer U a n
    have hS (y) : y ∈ S ↔ ∃ n, y ∈ g.exploreLayer U a n := by simp [S]
    have ha : a ∈ S := (hS a).mpr ⟨0, by simp [exploreLayer]⟩
    have hc : ∀ e ∈ U, g.left e ∈ S ↔ g.right e ∈ S := by
      intro e he
      rw [hS, hS]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, g.mem_exploreLayer_succ.mpr
          (.inr ⟨e, he, .inl hn, .inr rfl⟩)⟩
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, g.mem_exploreLayer_succ.mpr
          (.inr ⟨e, he, .inr hn, .inl rfl⟩)⟩
    exact fun hx => (hS x).mp (g.cluster_min ha hc hx)
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      simp only [exploreLayer, Finset.mem_singleton] at hn
      exact hn.symm ▸ g.mem_cluster_self U a
    | succ n ih =>
      rcases g.mem_exploreLayer_succ.mp hn with hx | ⟨e, he, hnear, hfar⟩
      · exact ih hx
      have hl : g.left e ∈ g.cluster U a :=
        hnear.elim (fun h => ih h) (fun h => (g.cluster_closed a he).mpr (ih h))
      rcases hfar with rfl | rfl
      · exact hl
      · exact (g.cluster_closed a he).mp hl

private theorem disjoint_cluster_iff_exploreLayer :
    Disjoint (g.cluster U a) T ↔ ∀ n, Disjoint (g.exploreLayer U a n) T := by
  constructor
  · intro h n
    exact h.mono_left fun _ hx => g.mem_cluster_iff_exploreLayer.mpr ⟨n, hx⟩
  · intro h
    refine Finset.disjoint_left.mpr fun x hx => ?_
    obtain ⟨n, hn⟩ := g.mem_cluster_iff_exploreLayer.mp hx
    exact Finset.disjoint_left.mp (h n) hn

/-- Inspect every edge incident to a reached vertex before the first layer
meeting the target. This includes absent edges and excludes edges examined
only from vertices in the first hitting layer. -/
def inspect (U : Finset E) (a : V) (T : Finset V) : Finset E :=
  Finset.univ.filter fun e => ∃ n, Disjoint (g.exploreLayer U a n) T ∧
    (g.left e ∈ g.exploreLayer U a n ∨ g.right e ∈ g.exploreLayer U a n)

theorem mem_inspect {e : E} :
    e ∈ g.inspect U a T ↔ ∃ n, Disjoint (g.exploreLayer U a n) T ∧
      (g.left e ∈ g.exploreLayer U a n ∨ g.right e ∈ g.exploreLayer U a n) := by
  simp only [inspect, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The two searches reach the same layer whenever at least one has not hit
the target. The induction only uses edges inspected by the first search. -/
private theorem exploreLayer_eq_of_agree
    (h : ∀ e ∈ g.inspect U a T, e ∈ U ↔ e ∈ W) (n : ℕ)
    (hd : Disjoint (g.exploreLayer U a n) T ∨ Disjoint (g.exploreLayer W a n) T) :
    g.exploreLayer U a n = g.exploreLayer W a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd' := hd.imp
      (Finset.disjoint_of_subset_left (g.exploreLayer_mono U a n.le_succ))
      (Finset.disjoint_of_subset_left (g.exploreLayer_mono W a n.le_succ))
    have he := ih hd'
    have hu : Disjoint (g.exploreLayer U a n) T := hd'.elim id fun hw => he.symm ▸ hw
    ext y
    rw [g.mem_exploreLayer_succ, g.mem_exploreLayer_succ, ← he]
    refine or_congr_right ?_
    constructor
    · rintro ⟨e, heU, hnear, hfar⟩
      exact ⟨e, (h e (g.mem_inspect.mpr ⟨n, hu, hnear⟩)).mp heU, hnear, hfar⟩
    · rintro ⟨e, heW, hnear, hfar⟩
      exact ⟨e, (h e (g.mem_inspect.mpr ⟨n, hu, hnear⟩)).mpr heW, hnear, hfar⟩

/-- Agreement on the inspected edges determines both the inspected set and
whether the search hits the target. -/
theorem inspect_congr (h : ∀ e ∈ g.inspect U a T, e ∈ U ↔ e ∈ W) :
    g.inspect U a T = g.inspect W a T ∧
      (¬ Disjoint (g.cluster U a) T ↔ ¬ Disjoint (g.cluster W a) T) := by
  constructor
  · ext e
    rw [g.mem_inspect, g.mem_inspect]
    constructor
    · rintro ⟨n, hd, he⟩
      refine ⟨n, ?_⟩
      rw [← g.exploreLayer_eq_of_agree h n (.inl hd)]
      exact ⟨hd, he⟩
    · rintro ⟨n, hd, he⟩
      refine ⟨n, ?_⟩
      rw [g.exploreLayer_eq_of_agree h n (.inr hd)]
      exact ⟨hd, he⟩
  · rw [g.disjoint_cluster_iff_exploreLayer, g.disjoint_cluster_iff_exploreLayer]
    refine not_congr (forall_congr' fun n => ?_)
    constructor
    · intro hd
      rwa [← g.exploreLayer_eq_of_agree h n (.inl hd)]
    · intro hd
      rwa [g.exploreLayer_eq_of_agree h n (.inr hd)]

/-- Replaying the exploration after changing only uninspected current states. -/
theorem inspect_occupied_congr {n n' : State E}
    (h : ∀ e ∈ g.inspect (occupied n) a T, n e = n' e) :
    g.inspect (occupied n) a T = g.inspect (occupied n') a T ∧
      (¬ Disjoint (g.cluster (occupied n) a) T ↔ ¬ Disjoint (g.cluster (occupied n') a) T) := by
  apply g.inspect_congr
  intro e he
  rw [mem_occupied, mem_occupied, h e he]

theorem hit_of_linked (h : g.Linked U a x) (hx : x ∈ T) : ¬ Disjoint (g.cluster U a) T :=
  Finset.not_disjoint_iff.mpr ⟨x, g.mem_cluster.mpr h, hx⟩

variable [DecidableEq E] {B C D : Finset E} {b c d : V}

/-- A link survives inspection if every layer from which edges are inspected
misses its component. Meeting the component on the hitting layer is harmless. -/
theorem linked_sdiff_inspect_of_disjoint (hb : g.Linked B x b)
    (hd : ∀ n, Disjoint (g.exploreLayer U a n) T →
      Disjoint (g.exploreLayer U a n) (g.cluster B x)) :
    g.Linked (B \ g.inspect U a T) x b := by
  let S := g.cluster (B \ g.inspect U a T) x
  have hs : S ⊆ g.cluster B x := g.cluster_mono Finset.sdiff_subset
  have closed : ∀ e ∈ B, g.left e ∈ S ↔ g.right e ∈ S := by
    intro e he
    by_cases hi : e ∈ g.inspect U a T
    · obtain ⟨n, hn, hnear⟩ := g.mem_inspect.mp hi
      have hl : g.left e ∉ g.cluster B x := by
        intro h
        rcases hnear with h' | h'
        · exact Finset.disjoint_left.mp (hd n hn) h' h
        · exact Finset.disjoint_left.mp (hd n hn) h' ((g.cluster_closed x he).mp h)
      exact iff_of_false (fun h => hl (hs h)) (fun h => hl ((g.cluster_closed x he).mpr (hs h)))
    · exact g.cluster_closed x (Finset.mem_sdiff.mpr ⟨he, hi⟩)
  exact g.mem_cluster.mp
    (g.cluster_min (g.mem_cluster_self (B \ g.inspect U a T) x) closed (g.mem_cluster.mpr hb))

/-- Two distinct arms cannot both be encountered strictly before their
respective targets when each target includes the other arm's component. -/
theorem linked_sdiff_inspect_or {S : Finset V}
    (hb : g.Linked B x b) (hc : g.Linked C x c)
    (hT : g.cluster C x ⊆ T) (hS : g.cluster B x ⊆ S) :
    g.Linked (B \ g.inspect U a T) x b ∨ g.Linked (C \ g.inspect U a S) x c := by
  by_cases h : ∀ n, Disjoint (g.exploreLayer U a n) T →
      Disjoint (g.exploreLayer U a n) (g.cluster B x)
  · exact .inl (g.linked_sdiff_inspect_of_disjoint hb h)
  push Not at h
  obtain ⟨n, hn, hb'⟩ := h
  refine .inr (g.linked_sdiff_inspect_of_disjoint hc fun m hm => ?_)
  rcases le_total m n with hmn | hnm
  · exact (hn.mono_left (g.exploreLayer_mono U a hmn)).mono_right hT
  · exact (hb' ((hm.mono_left (g.exploreLayer_mono U a hnm)).mono_right hS)).elim

private theorem two_le_three_indicators {P Q R : Prop} (hpq : P ∨ Q) (hpr : P ∨ R) (hqr : Q ∨ R) :
    (2 : ℝ) ≤ (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) := by
  by_cases hp : P
  · rcases hqr with hq | hr
    · rw [ite_eq_left hp, ite_eq_left hq]
      split <;> norm_num
    · rw [ite_eq_left hp, ite_eq_left hr]
      split <;> norm_num
  · rw [ite_eq_right hp, ite_eq_left (hpq.resolve_left hp), ite_eq_left (hpr.resolve_left hp)]
    norm_num

/-- For at least two choices of partner, the corresponding arm alone still
connects its endpoints after the red inspection. This includes ties and arms
of length zero. -/
theorem two_le_inspect_eligible_sdiff (a : V)
    (hb : g.Linked B x b) (hc : g.Linked C x c) (hd : g.Linked D x d) :
    (2 : ℝ) ≤ (if g.Linked (B \ g.inspect U a (g.cluster (C ∪ D) x)) x b then 1 else 0) +
      (if g.Linked (C \ g.inspect U a (g.cluster (B ∪ D) x)) x c then 1 else 0) +
      (if g.Linked (D \ g.inspect U a (g.cluster (B ∪ C) x)) x d then 1 else 0) := by
  apply two_le_three_indicators
  · exact g.linked_sdiff_inspect_or hb hc (g.cluster_mono Finset.subset_union_left)
      (g.cluster_mono Finset.subset_union_left)
  · exact g.linked_sdiff_inspect_or hb hd (g.cluster_mono Finset.subset_union_right)
      (g.cluster_mono Finset.subset_union_left)
  · exact g.linked_sdiff_inspect_or hc hd (g.cluster_mono Finset.subset_union_right)
      (g.cluster_mono Finset.subset_union_right)

omit [Fintype V] in
private theorem linked_sdiff_indicator_le (U B A : Finset E) (x b : V) :
    (if g.Linked (B \ A) x b then (1 : ℝ) else 0) ≤
      (if g.Linked ((U ∪ B) \ A) x b then 1 else 0) := by
  split
  · next h =>
      rw [ite_eq_left (h.mono (Finset.sdiff_subset_sdiff_left A Finset.subset_union_right))]
  · split <;> norm_num

/-- At least two partners are eligible for switching along the occupied
union outside the inspected edges. Each target depends only on the union of
the other two arms, so it is unchanged by their recoloring. -/
theorem two_le_inspect_eligible (a : V)
    (hb : g.Linked B x b) (hc : g.Linked C x c) (hd : g.Linked D x d) :
    (2 : ℝ) ≤ (if g.Linked ((U ∪ B) \ g.inspect U a (g.cluster (C ∪ D) x)) x b then 1 else 0) +
      (if g.Linked ((U ∪ C) \ g.inspect U a (g.cluster (B ∪ D) x)) x c then 1 else 0) +
      (if g.Linked ((U ∪ D) \ g.inspect U a (g.cluster (B ∪ C) x)) x d then 1 else 0) := by
  refine (g.two_le_inspect_eligible_sdiff (U := U) a hb hc hd).trans ?_
  exact add_le_add (add_le_add (g.linked_sdiff_indicator_le U B _ x b)
    (g.linked_sdiff_indicator_le U C _ x c)) (g.linked_sdiff_indicator_le U D _ x d)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
