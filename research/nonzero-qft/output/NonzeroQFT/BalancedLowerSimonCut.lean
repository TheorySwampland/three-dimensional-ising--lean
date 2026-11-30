module

public import NonzeroQFT.BalancedLowerSimonExpansion

/-! A binary edge configuration with sources on opposite sides of a cut
has an active crossing reached from its inside source by an internal chain. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped symmDiff

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- The edges with both endpoints in the selected vertex set. -/
def innerEdges (left right : E → V) (W : Finset V) (D : Finset E) : Finset E :=
  D.filter fun e => left e ∈ W ∧ right e ∈ W

/-- Edges with exactly one endpoint in the selected vertex set. -/
def crossingEdges (left right : E → V) (W : Finset V) (D : Finset E) : Finset E :=
  D.filter fun e => ¬ (left e ∈ W ↔ right e ∈ W)

def crossingInside (left right : E → V) (W : Finset V) (e : E) : V :=
  if left e ∈ W then left e else right e

def crossingOutside (left right : E → V) (W : Finset V) (e : E) : V :=
  if left e ∈ W then right e else left e

theorem binaryBoundary_symmDiff (left right : E → V) (A B : Finset E) :
    binaryBoundary left right (A ∆ B) = binaryBoundary left right A + binaryBoundary left right B := by
  unfold binaryBoundary
  rw [← Current.boundary_add]
  congr 1
  funext e
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [Finset.mem_symmDiff, hA, hB, CharTwo.add_self_eq_zero]

theorem binaryBoundary_singleton (left right : E → V) (e : E) :
    binaryBoundary left right {e} = Current.vertex (left e) + Current.vertex (right e) := by
  simp [binaryBoundary_eq_sum]

private theorem vertex_add_self (x : V) : Current.vertex x + Current.vertex x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero _

private def CutJoined (left right : E → V) (A : Finset E) (a b : V) : Prop :=
  ∃ P ⊆ A, binaryBoundary left right P = Current.vertex a + Current.vertex b

private theorem CutJoined.refl (left right : E → V) (A : Finset E) (a : V) :
    CutJoined left right A a a := by
  refine ⟨∅, Finset.empty_subset _, ?_⟩
  simp [binaryBoundary_eq_sum, vertex_add_self]

private theorem CutJoined.symm {left right : E → V} {A : Finset E} {a b : V}
    (h : CutJoined left right A a b) : CutJoined left right A b a := by
  obtain ⟨P, hP, hboundary⟩ := h
  exact ⟨P, hP, hboundary.trans (add_comm _ _)⟩

private theorem CutJoined.trans {left right : E → V} {A : Finset E} {a b c : V}
    (hab : CutJoined left right A a b) (hbc : CutJoined left right A b c) :
    CutJoined left right A a c := by
  obtain ⟨P, hP, hp⟩ := hab
  obtain ⟨Q, hQ, hq⟩ := hbc
  refine ⟨P ∆ Q, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_symmDiff.mp he with he | he
    · exact hP he.1
    · exact hQ he.1
  · rw [binaryBoundary_symmDiff, hp, hq, add_assoc, ← add_assoc (Current.vertex b),
      vertex_add_self, zero_add]

private theorem cutJoined_edge {left right : E → V} {A : Finset E} {e : E} (he : e ∈ A) :
    CutJoined left right A (left e) (right e) :=
  ⟨{e}, Finset.singleton_subset_iff.mpr he, binaryBoundary_singleton left right e⟩

private theorem sum_vertex (C : Finset V) (x : V) :
    (∑ v ∈ C, Current.vertex x v) = if x ∈ C then 1 else 0 := by
  simp_rw [Current.vertex, Pi.single_apply]
  exact Finset.sum_ite_eq' C x fun _ => 1

omit [Fintype E] [DecidableEq E] in
theorem crossingEnds {left right : E → V} {W : Finset V} {D : Finset E} {e : E}
    (he : e ∈ crossingEdges left right W D) :
    crossingInside left right W e ∈ W ∧ crossingOutside left right W e ∉ W := by
  have hc := (Finset.mem_filter.mp he).2
  by_cases h : left e ∈ W
  · have hn : right e ∉ W := fun hr => hc ⟨fun _ => hr, fun _ => h⟩
    simp [crossingInside, crossingOutside, h, hn]
  · have hr : right e ∈ W := by
      by_contra hn
      exact hc ⟨fun hl => (h hl).elim, fun hr => (hn hr).elim⟩
    simp [crossingInside, crossingOutside, h, hr]

omit [Fintype E] [DecidableEq E] in
theorem crossing_boundary_singleton (left right : E → V) (W : Finset V) (e : E) :
    Current.vertex (left e) + Current.vertex (right e) =
      Current.vertex (crossingInside left right W e) + Current.vertex (crossingOutside left right W e) := by
  by_cases h : left e ∈ W <;> simp [crossingInside, crossingOutside, h, add_comm]

/-- A crossing edge and an internal source-changing chain can be chosen from
the active edge set alone. This choice can consequently be recovered after
switching the chain between two configurations. -/
theorem exists_cutChain [Fintype V] (left right : E → V) (D : Finset E)
    (Vinside : Finset V) {a z : V} (ha : a ∈ Vinside) (hz : z ∉ Vinside)
    (hD : binaryBoundary left right D = Current.vertex a + Current.vertex z) :
    ∃ e ∈ crossingEdges left right Vinside D,
      ∃ P ⊆ innerEdges left right Vinside D,
        binaryBoundary left right P = Current.vertex a + Current.vertex (crossingInside left right Vinside e) := by
  classical
  let A := innerEdges left right Vinside D
  let C : Finset V := Finset.univ.filter (CutJoined left right A a)
  have hC (v : V) : v ∈ C ↔ CutJoined left right A a v := by simp [C]
  have haC : a ∈ C := (hC _).2 (CutJoined.refl _ _ _ _)
  have hCW : C ⊆ Vinside := by
    intro v hvC
    by_contra hv
    obtain ⟨P, hP, hboundary⟩ := (hC v).mp hvC
    have hzero : binaryBoundary left right P v = 0 := by
      rw [binaryBoundary_eq_sum, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro e he
      obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp (hP he)).2
      have hl' : v ≠ left e := fun h => hv (h ▸ hl)
      have hr' : v ≠ right e := fun h => hv (h ▸ hr)
      simp [Current.vertex, Pi.single_eq_of_ne hl', Pi.single_eq_of_ne hr']
    rw [hboundary] at hzero
    have hva : v ≠ a := fun h => hv (h ▸ ha)
    simp [Current.vertex, Pi.single_eq_of_ne hva] at hzero
  have hzC : z ∉ C := fun h => hz (hCW h)
  have hcut : ∃ e ∈ D, ¬ (left e ∈ C ↔ right e ∈ C) := by
    by_contra! hc
    have hzero : ∑ v ∈ C, binaryBoundary left right D v = 0 := by
      simp_rw [binaryBoundary_eq_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e he
      simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, sum_vertex, sum_vertex]
      by_cases hl : left e ∈ C
      · simp [hl, (hc e he).mp hl, CharTwo.add_self_eq_zero]
      · simp [hl, (hc e he).not.mp hl]
    rw [hD] at hzero
    simp only [Pi.add_apply] at hzero
    rw [Finset.sum_add_distrib, sum_vertex, sum_vertex] at hzero
    simp [haC, hzC] at hzero
  obtain ⟨e, heD, heCut⟩ := hcut
  by_cases hl : left e ∈ C
  · have hr : right e ∉ C := fun hr => heCut ⟨fun _ => hr, fun _ => hl⟩
    have hleft : left e ∈ Vinside := hCW hl
    have hright : right e ∉ Vinside := by
      intro hh
      exact hr ((hC _).2 ((hC _).1 hl |>.trans (cutJoined_edge
        (Finset.mem_filter.mpr ⟨heD, hleft, hh⟩))))
    refine ⟨e, Finset.mem_filter.mpr ⟨heD, ?_⟩, ?_⟩
    · simp [hleft, hright]
    · simpa [crossingInside, hleft, CutJoined, A] using (hC _).mp hl
  · have hr : right e ∈ C := by
      by_contra hh
      exact heCut ⟨fun h => (hl h).elim, fun h => (hh h).elim⟩
    have hright : right e ∈ Vinside := hCW hr
    have hleft : left e ∉ Vinside := by
      intro hh
      exact hl ((hC _).2 ((hC _).1 hr |>.trans
        (cutJoined_edge (Finset.mem_filter.mpr ⟨heD, hh, hright⟩)).symm))
    refine ⟨e, Finset.mem_filter.mpr ⟨heD, ?_⟩, ?_⟩
    · simp [hleft, hright]
    · simpa [crossingInside, hleft, CutJoined, A] using (hC _).mp hr

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
