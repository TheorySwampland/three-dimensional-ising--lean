module

public import NonGaussianQFT.Current.Basic

/-! Factoring a finite random current over two disjoint induced graphs when
there are no occupied edges between them. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {x y : V} {A B : Finset E} {D S T : Finset V} {p q : Source V} {n : State E}

/-- Keep the current on the prescribed set of edges, putting zero elsewhere. -/
def cut (A : Finset E) (n : State E) : State E := fun e => if e ∈ A then n e else 0

/-- A source function vanishes outside the prescribed region. -/
def SupportedIn (p : Source V) (D : Finset V) : Prop := ∀ x ∉ D, p x = 0

theorem occupied_cut (A : Finset E) (n : State E) : occupied (cut A n) = occupied n ∩ A := by
  ext e
  by_cases he : e ∈ A <;> simp [cut, he]

theorem occupied_cut_subset (A : Finset E) (n : State E) : occupied (cut A n) ⊆ A := by
  rw [occupied_cut]
  exact Finset.inter_subset_right

theorem cut_eq_self (hn : occupied n ⊆ A) : cut A n = n := by
  funext e
  by_cases he : e ∈ A
  · simp [cut, he]
  · have hz : n e = 0 := by_contra fun h => he (hn (mem_occupied.mpr h))
    simp [cut, he, hz]

omit [Fintype V] [DecidableEq V] in
theorem supportedIn_zero (D : Finset V) : SupportedIn 0 D := fun _ _ => rfl

omit [Fintype V] in
theorem supportedIn_pair (hx : x ∈ D) (hy : y ∈ D) : SupportedIn (pair x y) D := by
  intro z hz
  have hzx : z ≠ x := fun h => hz (h ▸ hx)
  have hzy : z ≠ y := fun h => hz (h ▸ hy)
  simp [pair, Current.vertex, Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne hzy]

omit [Fintype V] [DecidableEq V] in
theorem SupportedIn.mono (hp : SupportedIn p S) (h : S ⊆ D) : SupportedIn p D :=
  fun x hx => hp x fun h' => hx (h h')

omit [Fintype V] [DecidableEq V] in
theorem SupportedIn.add (hp : SupportedIn p D) (hq : SupportedIn q D) : SupportedIn (p + q) D := by
  intro x hx
  rw [Pi.add_apply, hp x hx, hq x hx, add_zero]

omit [Fintype V] in
private theorem add_eq_add_iff_of_disjoint {p' q' : Source V}
    (hst : Disjoint S T) (hp : SupportedIn p S) (hq : SupportedIn q T)
    (hp' : SupportedIn p' S) (hq' : SupportedIn q' T) :
    p + q = p' + q' ↔ p = p' ∧ q = q' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => congrArg₂ (· + ·) h₁ h₂⟩
  have h₁ : p = p' := by
    funext x
    by_cases hx : x ∈ S
    · have ht := Finset.disjoint_left.mp hst hx
      simpa only [Pi.add_apply, hq x ht, hq' x ht, add_zero] using congrFun h x
    · rw [hp x hx, hp' x hx]
  rw [h₁] at h
  exact ⟨h₁, add_left_cancel h⟩

/-- Inverse to cutting on currents supported by two disjoint edge sets. -/
private def glue (A : Finset E) (a b : State E) : State E :=
  fun e => if e ∈ A then a e else b e

private theorem occupied_glue_subset {a b : State E} (A : Finset E) (hb : occupied b ⊆ B) :
    occupied (glue A a b) ⊆ A ∪ B := by
  intro e he
  by_cases ha : e ∈ A
  · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_right _ (hb (by simpa [glue, ha] using he))

private theorem glue_cut (hn : occupied n ⊆ A ∪ B) : glue A (cut A n) (cut B n) = n := by
  funext e
  by_cases ha : e ∈ A
  · simp [glue, cut, ha]
  by_cases hb : e ∈ B
  · simp [glue, cut, ha, hb]
  have hz : n e = 0 := by
    by_contra he
    exact (Finset.mem_union.mp (hn (mem_occupied.mpr he))).elim ha hb
  simp [glue, cut, hz]

private theorem cut_glue {a b : State E} (h : Disjoint A B) (ha : occupied a ⊆ A)
    (hb : occupied b ⊆ B) :
    (cut A (glue A a b), cut B (glue A a b)) = (a, b) := by
  apply Prod.ext
  · refine Eq.trans ?_ (cut_eq_self ha)
    funext e
    by_cases he : e ∈ A <;> simp [cut, glue, he]
  · refine Eq.trans ?_ (cut_eq_self hb)
    funext e
    by_cases he : e ∈ B
    · simp [cut, glue, he, Finset.disjoint_right.mp h he]
    · simp [cut, he]

namespace Graph

variable (g : Graph V E)

omit [Fintype V] [DecidableEq E] in
theorem edges_mono (h : S ⊆ D) : g.edges S ⊆ g.edges D := by
  intro e he
  obtain ⟨hl, hr⟩ := (g.mem_edges).mp he
  exact (g.mem_edges).mpr ⟨h hl, h hr⟩

omit [Fintype V] [DecidableEq E] in
theorem edges_disjoint (h : Disjoint S T) : Disjoint (g.edges S) (g.edges T) := by
  refine Finset.disjoint_left.mpr fun _ he he' => ?_
  exact Finset.disjoint_left.mp h ((g.mem_edges).mp he).1 ((g.mem_edges).mp he').1

omit [Fintype V] [DecidableEq E] in
theorem source_supportedIn (hn : occupied n ⊆ g.edges D) : SupportedIn (g.source n) D := by
  intro x hx
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : n e = 0
  · simp [parity, he]
  obtain ⟨hl, hr⟩ := (g.mem_edges).mp (hn (mem_occupied.mpr he))
  have hxl : x ≠ g.left e := fun h => hx (h ▸ hl)
  have hxr : x ≠ g.right e := fun h => hx (h ▸ hr)
  simp [Current.vertex, Pi.single_eq_of_ne hxl, Pi.single_eq_of_ne hxr]

/-- Nonzero mass forces the assigned source and both support conditions. -/
theorem mass_ne_zero (hn : g.mass D p n ≠ 0) :
    g.source n = p ∧ occupied n ⊆ g.edges D ∧ SupportedIn p D := by
  have hs : g.source n = p := by
    by_contra h
    exact hn (by simp [mass, h])
  have ho : occupied n ⊆ g.edges D := by
    by_contra h
    exact hn (by simp [mass, hs, weight, h])
  exact ⟨hs, ho, hs ▸ g.source_supportedIn ho⟩

theorem source_eq_of_mass_ne_zero (hn : g.mass D p n ≠ 0) : g.source n = p :=
  (g.mass_ne_zero hn).1

theorem occupied_subset_of_mass_ne_zero (hn : g.mass D p n ≠ 0) : occupied n ⊆ g.edges D :=
  (g.mass_ne_zero hn).2.1

theorem supportedIn_of_mass_ne_zero (hn : g.mass D p n ≠ 0) : SupportedIn p D :=
  (g.mass_ne_zero hn).2.2

omit [Fintype V] in
theorem source_split (h : Disjoint A B) (hn : occupied n ⊆ A ∪ B) :
    g.source n = g.source (cut A n) + g.source (cut B n) := by
  have hpar : parity n = parity (cut A n) + parity (cut B n) := by
    funext e
    by_cases ha : e ∈ A
    · simp [parity, cut, ha, Finset.disjoint_left.mp h ha]
    by_cases hb : e ∈ B
    · simp [parity, cut, ha, hb]
    have hz : n e = 0 := by
      by_contra hne
      exact (Finset.mem_union.mp (hn (mem_occupied.mpr hne))).elim ha hb
    simp [parity, cut, hz]
  unfold source
  rw [hpar, Current.boundary_add]

omit [Fintype V] in
theorem weight_split (hst : Disjoint S T) (hn : occupied n ⊆ g.edges S ∪ g.edges T) :
    g.weight (S ∪ T) n =
      g.weight S (cut (g.edges S) n) * g.weight T (cut (g.edges T) n) := by
  have ho : occupied n ⊆ g.edges (S ∪ T) :=
    hn.trans (Finset.union_subset (g.edges_mono Finset.subset_union_left)
      (g.edges_mono Finset.subset_union_right))
  simp only [weight, ho, occupied_cut_subset, ite_true, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have hz : edgeWeight (g.coupling e) 0 = 1 := rfl
  by_cases hs : e ∈ g.edges S
  · simp [cut, hs, Finset.disjoint_left.mp (g.edges_disjoint hst) hs, hz]
  by_cases ht : e ∈ g.edges T
  · simp [cut, hs, ht, hz]
  have hzero : n e = 0 := by
    by_contra hne
    exact (Finset.mem_union.mp (hn (mem_occupied.mpr hne))).elim hs ht
  simp [cut, hzero, hz]

/-- The boundary and the edge weights factor separately, including when some
couplings vanish or when the induced graphs have isolated vertices. -/
theorem mass_split (hst : Disjoint S T) (hp : SupportedIn p S) (hq : SupportedIn q T)
    (hn : occupied n ⊆ g.edges S ∪ g.edges T) :
    g.mass (S ∪ T) (p + q) n =
      g.mass S p (cut (g.edges S) n) * g.mass T q (cut (g.edges T) n) := by
  have hsp := g.source_supportedIn (occupied_cut_subset (g.edges S) n)
  have htq := g.source_supportedIn (occupied_cut_subset (g.edges T) n)
  simp only [mass, g.source_split (g.edges_disjoint hst) hn,
    add_eq_add_iff_of_disjoint hst hsp htq hp hq, g.weight_split hst hn]
  by_cases hs : g.source (cut (g.edges S) n) = p <;> simp [hs]

/-- On the event of no crossing, summing any observable of the two restrictions
is exactly the independent sum over currents on the two induced subgraphs. -/
theorem sum_mass_split (hst : Disjoint S T) (hp : SupportedIn p S) (hq : SupportedIn q T)
    (F : State E → State E → ℝ) :
    (∑ n : State E, g.mass (S ∪ T) (p + q) n *
      (if occupied n ⊆ g.edges S ∪ g.edges T then
        F (cut (g.edges S) n) (cut (g.edges T) n) else 0)) =
    ∑ a : State E, ∑ b : State E, g.mass S p a * g.mass T q b * F a b := by
  let X := Finset.univ.filter (fun n : State E => occupied n ⊆ g.edges S ∪ g.edges T)
  let Y := Finset.univ.filter (fun w : State E × State E =>
    occupied w.1 ⊆ g.edges S ∧ occupied w.2 ⊆ g.edges T)
  let W (w : State E × State E) := g.mass S p w.1 * g.mass T q w.2 * F w.1 w.2
  calc
    _ = ∑ n ∈ X, g.mass (S ∪ T) (p + q) n * F (cut (g.edges S) n) (cut (g.edges T) n) := by
      simp only [X, Finset.sum_filter, mul_ite, mul_zero]
    _ = ∑ w ∈ Y, W w := by
      refine Finset.sum_nbij' (fun n => (cut (g.edges S) n, cut (g.edges T) n))
        (fun w => glue (g.edges S) w.1 w.2) ?_ ?_ ?_ ?_ ?_
      · intro n _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          occupied_cut_subset _ _, occupied_cut_subset _ _⟩
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          occupied_glue_subset _ (Finset.mem_filter.mp hw).2.2⟩
      · intro n hn
        exact glue_cut (Finset.mem_filter.mp hn).2
      · intro w hw
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hw).2
        exact cut_glue (g.edges_disjoint hst) ha hb
      · intro n hn
        rw [g.mass_split hst hp hq (Finset.mem_filter.mp hn).2]
    _ = ∑ w, W w := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w hw h
      by_cases ha : g.mass S p w.1 = 0
      · simp [W, ha]
      by_cases hb : g.mass T q w.2 = 0
      · simp [W, hb]
      exact (h (Finset.mem_filter.mpr ⟨hw, g.occupied_subset_of_mass_ne_zero ha,
        g.occupied_subset_of_mass_ne_zero hb⟩)).elim
    _ = _ := Fintype.sum_prod_type W

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
