module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

/-! Source switching on a fixed finite family of labeled bond copies. Colors and sources
are recorded modulo two. A connecting set of bond copies changes the source pair by symmetric
difference, by switching the color of each copy in the set. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Current

open scoped BigOperators

variable {V E I : Type*} [DecidableEq V] [Fintype E]

/-- A labeled insertion contributes one source at its site. -/
def vertex (v : V) : V → ZMod 2 := Pi.single v 1

/-- The odd-degree source indicator of a color, for a family of labeled edge copies. -/
def boundary (left right : E → V) (c : E → ZMod 2) : V → ZMod 2 :=
  fun v => ∑ e, c e * (vertex (left e) v + vertex (right e) v)

theorem boundary_add (left right : E → V) (c d : E → ZMod 2) :
    boundary left right (c + d) = boundary left right c + boundary left right d := by
  funext v
  simp only [boundary, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A pair of sites can be the odd-degree boundary of a subset of the copies. -/
def Joined (left right : E → V) (x y : V) : Prop :=
  ∃ c : E → ZMod 2, boundary left right c = vertex x + vertex y

private theorem vertex_add_self (x : V) : vertex x + vertex x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero _

private theorem Joined.refl (left right : E → V) (x : V) : Joined left right x x := by
  refine ⟨0, ?_⟩
  rw [vertex_add_self]
  funext v
  simp [boundary]

private theorem Joined.symm {left right : E → V} {x y : V} (h : Joined left right x y) :
    Joined left right y x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, add_comm (vertex x) (vertex y) ▸ hc⟩

private theorem Joined.trans {left right : E → V} {x y z : V}
    (hxy : Joined left right x y) (hyz : Joined left right y z) : Joined left right x z := by
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨d, hd⟩ := hyz
  refine ⟨c + d, ?_⟩
  rw [boundary_add, hc, hd, add_assoc, ← add_assoc (vertex y), vertex_add_self, zero_add]

private theorem joined_edge [DecidableEq E] (left right : E → V) (e : E) :
    Joined left right (left e) (right e) := by
  refine ⟨Pi.single e 1, ?_⟩
  funext v
  unfold boundary
  rw [Finset.sum_eq_single e]
  · simp
  · intro d _ hd
    simp [Pi.single_eq_of_ne hd]
  · simp

/-- In a complete current whose sources are the insertion labels modulo two, every label
has another label in its component. Labels with coincident sites are allowed. -/
theorem exists_joined_partner [Fintype V] [Fintype I] (left right : E → V)
    (z : I → V) (a : I) (hsource : boundary left right 1 = ∑ i, vertex (z i)) :
    ∃ j, j ≠ a ∧ Joined left right (z a) (z j) := by
  classical
  let C : Finset V := Finset.univ.filter (Joined left right (z a))
  have hC (x : V) : x ∈ C ↔ Joined left right (z a) x := by simp [C]
  have hVertex (x : V) : (∑ v ∈ C, vertex x v) = if x ∈ C then 1 else 0 := by
    simp_rw [vertex, Pi.single_apply]
    exact Finset.sum_ite_eq' C x fun _ => 1
  have hBoundary : (∑ v ∈ C, boundary left right 1 v) = 0 := by
    simp only [boundary, Pi.one_apply, one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [Finset.sum_add_distrib, hVertex, hVertex]
    have hedge := joined_edge left right e
    have hEnds : left e ∈ C ↔ right e ∈ C :=
      ⟨fun h => (hC _).2 ((hC _).1 h |>.trans hedge),
        fun h => (hC _).2 ((hC _).1 h |>.trans hedge.symm)⟩
    by_cases h : left e ∈ C
    · simp [h, hEnds.mp h, CharTwo.add_self_eq_zero]
    · simp [h, hEnds.not.mp h]
  rw [hsource] at hBoundary
  simp only [Finset.sum_apply] at hBoundary
  rw [Finset.sum_comm] at hBoundary
  simp_rw [hVertex] at hBoundary
  by_contra h
  push Not at h
  rw [Finset.sum_eq_single a] at hBoundary
  · simp [(hC _).2 (Joined.refl left right (z a))] at hBoundary
  · intro j _ hj
    simp [(hC _).not.mpr (h j hj)]
  · simp

/-- A coloring with prescribed source functions for its two complementary colors. -/
abbrev ColorFiber (left right : E → V) (p q : V → ZMod 2) :=
  {c : E → ZMod 2 // boundary left right c = p ∧ boundary left right (1 - c) = q}

/-- Switching the colors on a subset changes both sources by its boundary. -/
def switch (left right : E → V) (p q : V → ZMod 2) (d : E → ZMod 2) :
    ColorFiber left right p q ≃
      ColorFiber left right (p + boundary left right d) (q + boundary left right d) := by
  have hComplement (c : E → ZMod 2) : 1 - (c + d) = (1 - c) + d := by
    funext e
    simp [CharTwo.sub_eq_add, add_assoc]
  have hCancel (u v : V → ZMod 2) : u + v + v = u := by
    funext x
    exact CharTwo.add_cancel_right _ _
  refine
    { toFun := fun c => ⟨c.val + d, ?_, ?_⟩
      invFun := fun c => ⟨c.val + d, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [boundary_add, c.property.1]
  · rw [hComplement, boundary_add, c.property.2]
  · rw [boundary_add, c.property.1, hCancel]
  · rw [hComplement, boundary_add, c.property.2, hCancel]
  · intro c
    apply Subtype.ext
    funext e
    exact CharTwo.add_cancel_right _ _
  · intro c
    apply Subtype.ext
    funext e
    exact CharTwo.add_cancel_right _ _

/-- Number of colorings with the prescribed two source functions. -/
def colorCount [Fintype V] (left right : E → V) (p q : V → ZMod 2) : ℕ := by
  classical
  exact Fintype.card (ColorFiber left right p q)

private theorem sources_erase_pair [Fintype I] [DecidableEq I] (z : I → V) (a j : I)
    (hj : j ≠ a) :
    (∑ i ∈ (Finset.univ.erase a).erase j, vertex (z i)) =
      (∑ i, vertex (z i)) + (vertex (z a) + vertex (z j)) := by
  have ha : (∑ i ∈ Finset.univ.erase a, vertex (z i)) + vertex (z a) =
      ∑ i, vertex (z i) := Finset.sum_erase_add _ _ (Finset.mem_univ a)
  have hj' : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hjs : (∑ i ∈ (Finset.univ.erase a).erase j, vertex (z i)) + vertex (z j) =
      ∑ i ∈ Finset.univ.erase a, vertex (z i) := Finset.sum_erase_add _ _ hj'
  rw [← ha, ← hjs]
  funext v
  simp only [Pi.add_apply]
  symm
  calc
    _ = (∑ i ∈ (Finset.univ.erase a).erase j, vertex (z i)) v +
        ((vertex (z a) v + vertex (z a) v) + (vertex (z j) v + vertex (z j) v)) := by
      ac_rfl
    _ = _ := by simp [CharTwo.add_self_eq_zero]

/-- One-step Wick counting inequality at fixed total current. The anchor can be paired
with any other insertion in its component, including one at the same site. -/
theorem colorCount_le_sum_erase_pair [Fintype V] [Fintype I] [DecidableEq I]
    (left right : E → V) (z : I → V) (a : I) :
    colorCount left right (∑ i, vertex (z i)) 0 ≤
      ∑ j ∈ Finset.univ.erase a, colorCount left right
        (∑ i ∈ (Finset.univ.erase a).erase j, vertex (z i)) (vertex (z a) + vertex (z j)) := by
  classical
  let p := ∑ i, vertex (z i)
  by_cases h : Nonempty (ColorFiber left right p 0)
  · obtain ⟨c⟩ := h
    have hfull : boundary left right 1 = p := by
      have hc : c.val + (1 - c.val) = 1 := by rw [add_comm, sub_add_cancel]
      rw [← hc, boundary_add, c.property.1, c.property.2, add_zero]
    obtain ⟨j, hja, d, hd⟩ := exists_joined_partner left right z a hfull
    have hCard : colorCount left right p 0 = colorCount left right
        (p + boundary left right d) (0 + boundary left right d) :=
      Fintype.card_congr (switch left right p 0 d)
    change colorCount left right p 0 ≤ _
    rw [hCard, hd, zero_add, ← sources_erase_pair z a j hja]
    exact Finset.single_le_sum (f := fun j => colorCount left right
      (∑ i ∈ (Finset.univ.erase a).erase j, vertex (z i)) (vertex (z a) + vertex (z j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)
  · let _ : IsEmpty (ColorFiber left right p 0) := not_nonempty_iff.mp h
    change colorCount left right p 0 ≤ _
    simp [colorCount]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Current
