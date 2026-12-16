module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete indices for the dyadic cubical decomposition. The core has
side 2N in grid units. Each subsequent layer has outer side 4N and inner
side 2N. The local unit doubles when the physical radius doubles. -/

@[expose] public section
namespace UniqueCFT.Observation.Tiling

open Finset

/-- Lower corners of unit cells on a three-dimensional grid. -/
abbrev Index := Fin 3 → ℤ

/-- Cubical cells whose coordinates run from -n through n-1. -/
def box (n : ℕ) : Finset Index :=
  Fintype.piFinset fun _ => Ico (-(n : ℤ)) n

theorem mem_box {n : ℕ} {z : Index} :
    z ∈ box n ↔ ∀ i, -(n : ℤ) ≤ z i ∧ z i < n := by
  simp only [box, Fintype.mem_piFinset, mem_Ico]

@[simp] theorem box_zero : box 0 = ∅ := by
  ext z
  simp only [mem_box, notMem_empty, iff_false]
  intro h
  have := h 0
  omega

theorem box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro z hz
  exact mem_box.mpr fun i => by
    have := mem_box.mp hz i
    omega

@[simp] theorem card_box (n : ℕ) : #(box n) = (2 * n) ^ 3 := by
  rw [box, Fintype.card_piFinset_const]
  rw [Int.card_Ico, show ((n : ℤ) - -(n : ℤ)).toNat = 2 * n by omega]

/-- Inner radius in local grid units. Layer zero is the core. -/
def inner (N k : ℕ) : ℕ := if k = 0 then 0 else N

/-- Outer radius in local grid units. -/
def outer (N k : ℕ) : ℕ := inner N k + N

/-- Layer k with scale d/N, where d = 1 in the core and d = 2^(k-1) outside. -/
def layer (N k : ℕ) : Finset Index := box (outer N k) \ box (inner N k)

/-- The inner boundary strip has width 5M, capped at the layer width.
The core has no inner boundary. -/
def innerCut (N M k : ℕ) : ℕ := if k = 0 then 0 else min (2 * N) (N + 5 * M)

/-- Removing five localization radii from both interfaces leaves ordinary cells. -/
def ordinary (N M k : ℕ) : Finset Index :=
  box (outer N k - 5 * M) \ box (innerCut N M k)

/-- Boundary cells, including the outer boundary of the final layer. -/
def exceptional (N M k : ℕ) : Finset Index := layer N k \ ordinary N M k

@[simp] theorem layer_zero (N : ℕ) : layer N 0 = box N := by
  simp [layer, outer, inner]

@[simp] theorem layer_succ (N k : ℕ) : layer N (k + 1) = box (2 * N) \ box N := by
  simp [layer, outer, inner, two_mul]

theorem card_layer_zero (N : ℕ) : #(layer N 0) = 8 * N ^ 3 := by
  rw [layer_zero, card_box]
  ring

theorem card_layer_succ (N k : ℕ) : #(layer N (k + 1)) = 56 * N ^ 3 := by
  rw [layer_succ, card_sdiff_of_subset (box_mono (show N ≤ 2 * N by omega)), card_box, card_box]
  rw [show (2 * (2 * N)) ^ 3 = 56 * N ^ 3 + (2 * N) ^ 3 by ring, Nat.add_sub_cancel]

theorem ordinary_subset (N M k : ℕ) : ordinary N M k ⊆ layer N k := by
  have h : inner N k ≤ innerCut N M k := by
    unfold inner innerCut
    split <;> omega
  intro z hz
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨box_mono (Nat.sub_le _ _) ha, fun hc => hb (box_mono h hc)⟩

theorem exceptional_subset (N M k : ℕ) : exceptional N M k ⊆ layer N k :=
  sdiff_subset

theorem partition (N M k : ℕ) :
    ordinary N M k ∪ exceptional N M k = layer N k :=
  union_sdiff_of_subset (ordinary_subset N M k)

theorem disjoint (N M k : ℕ) :
    Disjoint (ordinary N M k) (exceptional N M k) :=
  disjoint_sdiff_self_right

/-- Split an arbitrary cell sum, preserving every boundary contribution. -/
theorem sum_layer {A : Type*} [AddCommMonoid A] (N M k : ℕ) (f : Index → A) :
    ∑ z ∈ layer N k, f z =
      ∑ z ∈ ordinary N M k, f z + ∑ z ∈ exceptional N M k, f z := by
  rw [← sum_union (disjoint N M k), partition]

/-- Both inner and outer boundary strips are included, even when they overlap. -/
theorem exceptional_cover (N M k : ℕ) :
    exceptional N M k ⊆ (box (outer N k) \ box (outer N k - 5 * M)) ∪
      (box (innerCut N M k) \ box (inner N k)) := by
  intro z hz
  simp only [exceptional, ordinary, layer, mem_sdiff, mem_union] at hz ⊢
  by_cases h : z ∈ box (outer N k - 5 * M)
  · exact Or.inr ⟨by_contra fun hn => hz.2 ⟨h, hn⟩, hz.1.2⟩
  · exact Or.inl ⟨hz.1.1, h⟩

/-- A strip in a cubical layer has at most its thickness times six faces
of side 4N. This bound includes all edge and corner cells. -/
theorem strip_count {a b M N : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * N)
    (ht : b ≤ a + 5 * M) :
    (#(box b \ box a) : ℝ) ≤ 480 * (M : ℝ) * (N : ℝ) ^ 2 := by
  rw [card_sdiff_of_subset (box_mono hab), Nat.cast_sub (card_le_card (box_mono hab)),
    card_box, card_box]
  push_cast
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ 2 * N := by exact_mod_cast hb
  have ha' := hab'.trans hb'
  have ht' : (b : ℝ) - a ≤ 5 * M := by
    rw [sub_le_iff_le_add', add_comm]
    exact_mod_cast (show b ≤ 5 * M + a by omega)
  calc
    _ = 8 * ((b : ℝ) - a) * (b ^ 2 + (b : ℝ) * a + (a : ℝ) ^ 2) := by ring
    _ ≤ 8 * (5 * (M : ℝ)) *
        ((2 * (N : ℝ)) ^ 2 + 2 * (N : ℝ) * (2 * N) + (2 * (N : ℝ)) ^ 2) := by
      gcongr
    _ = _ := by ring

/-- In fact the core has 8N³ cells and each outer layer has 56N³. -/
theorem layer_count (N k : ℕ) : (#(layer N k) : ℝ) ≤ 64 * (N : ℝ) ^ 3 := by
  cases k
  · rw [card_layer_zero]
    push_cast
    gcongr
    norm_num
  · rw [card_layer_succ]
    push_cast
    gcongr
    norm_num

theorem ordinary_count (N M k : ℕ) :
    (#(ordinary N M k) : ℝ) ≤ 64 * (N : ℝ) ^ 3 :=
  (Nat.cast_le.mpr (card_le_card (ordinary_subset N M k))).trans (layer_count N k)

/-- No smallness of M is needed, so a layer thinner than the two boundary
strips is also covered. -/
theorem exceptional_count (N M k : ℕ) :
    (#(exceptional N M k) : ℝ) ≤ 960 * (M : ℝ) * (N : ℝ) ^ 2 := by
  have ho : outer N k ≤ 2 * N := by unfold outer inner; split <;> omega
  have hi : inner N k ≤ innerCut N M k ∧ innerCut N M k ≤ 2 * N ∧
      innerCut N M k ≤ inner N k + 5 * M := by
    unfold innerCut inner
    split <;> omega
  have hb := strip_count (M := M) (a := outer N k - 5 * M) (Nat.sub_le _ _) ho (by omega)
  have ha := strip_count hi.1 hi.2.1 hi.2.2
  have hc := (card_le_card (exceptional_cover N M k)).trans (card_union_le _ _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  exact hc'.trans ((add_le_add hb ha).trans_eq (by ring))

/-- A common constant for both classes in every layer. -/
theorem counts (N M k : ℕ) :
    (#(ordinary N M k) : ℝ) ≤ 960 * (N : ℝ) ^ 3 ∧
    (#(exceptional N M k) : ℝ) ≤ 960 * (M : ℝ) * (N : ℝ) ^ 2 :=
  ⟨(ordinary_count N M k).trans (by gcongr; norm_num), exceptional_count N M k⟩

end UniqueCFT.Observation.Tiling
