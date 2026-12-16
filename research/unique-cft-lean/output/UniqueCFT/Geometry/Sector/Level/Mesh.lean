module

public import UniqueCFT.Geometry.Sector.Level.Grid
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite uniform mesh with two unbounded end cells. The end
index is quadratic in the denominator. Thus the bounded part expands
to the whole real line as the mesh is refined. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

namespace Mesh

variable {m : ℕ}

def lo (m : ℕ) : ℤ := -((m:ℤ)^2)
def hi (m : ℕ) : ℤ := (m:ℤ)^2

theorem lo_le_hi (m : ℕ) : lo m ≤ hi m := neg_le_self (sq_nonneg _)

abbrev Index (m : ℕ) := ↥(Finset.Icc (lo m) (hi m))

theorem bounds (i : Index m) : lo m ≤ i.val ∧ i.val ≤ hi m :=
  Finset.mem_Icc.mp i.property

def clamp (m : ℕ) (j : ℤ) : Index m :=
  ⟨max (lo m) (min (hi m) j), Finset.mem_Icc.mpr
    ⟨le_max_left _ _,max_le (lo_le_hi m) (min_le_left _ _)⟩⟩

theorem clamp_lower (m : ℕ) (j : ℤ) :
    (clamp m j).val ≠ lo m → (clamp m j).val ≤ j := by
  simp only [clamp]
  omega

theorem clamp_upper (m : ℕ) (j : ℤ) :
    (clamp m j).val ≠ hi m → j ≤ (clamp m j).val := by
  have h := lo_le_hi m
  simp only [clamp]
  omega

def left (i : Index m) : ℝ := (i.val : ℝ)/m
def right (i : Index m) : ℝ := ((i.val : ℝ)+1)/m

theorem width (i : Index m) : right i - left i = (m : ℝ)⁻¹ := by
  unfold right left
  ring

theorem sides (hm : 0 < m) (i : Index m) : left i < right i :=
  (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hm)).mpr (lt_add_one _)

def cell (i : Index m) : Set ℝ :=
  {x | (i.val = lo m ∨ left i ≤ x) ∧ (i.val = hi m ∨ x ≤ right i)}

def zone (i : Index m) : Set ℝ :=
  {x | (i.val = lo m ∨ left i < x) ∧ (i.val = hi m ∨ x < right i)}

theorem closed_strip (P Q : Prop) (a b : ℝ) :
    IsClosed {x | (P ∨ a ≤ x) ∧ (Q ∨ x ≤ b)} := by
  have h₁ : IsClosed {x | P ∨ a ≤ x} := by
    by_cases h : P
    · simp [h]
    simp only [h,false_or]
    exact isClosed_Ici
  have h₂ : IsClosed {x | Q ∨ x ≤ b} := by
    by_cases h : Q
    · simp [h]
    simp only [h,false_or]
    exact isClosed_Iic
  exact h₁.inter h₂

theorem closed_cell (i : Index m) : IsClosed (cell i) :=
  closed_strip _ _ (left i) (right i)

theorem zone_subset (i : Index m) : zone i ⊆ cell i :=
  fun _ hx => ⟨hx.1.imp_right le_of_lt, hx.2.imp_right le_of_lt⟩

theorem zone_nonempty (hm : 0 < m) (i : Index m) : (zone i).Nonempty := by
  obtain ⟨x,hx,hy⟩ := exists_between (sides hm i)
  exact ⟨x,Or.inr hx,Or.inr hy⟩

theorem covers (hm : 0 < m) (x : ℝ) : ∃ i : Index m, x ∈ cell i := by
  let j := ⌊x*m⌋
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨clamp m j, or_iff_not_imp_left.mpr ?_, or_iff_not_imp_left.mpr ?_⟩
  · intro h
    exact (div_le_iff₀ hp).mpr ((Int.cast_le.mpr (clamp_lower m j h)).trans (Int.floor_le _))
  intro h
  exact (le_div_iff₀ hp).mpr ((Int.lt_floor_add_one (x*m)).le.trans
    (add_le_add (Int.cast_le.mpr (clamp_upper m j h)) le_rfl))

private theorem ordered (hm : 0 < m) {i j : Index m} (h : i.val < j.val) :
    i.val ≠ hi m ∧ j.val ≠ lo m ∧ right i ≤ left j := by
  refine ⟨(h.trans_le (bounds j).2).ne, ((bounds i).1.trans_lt h).ne', ?_⟩
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm)).mpr (by
    exact_mod_cast (show i.val + 1 ≤ j.val by omega))

theorem unique (hm : 0 < m) {i j : Index m} {x : ℝ} (hx : x ∈ zone i) (hy : x ∈ cell j) :
    i = j := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · obtain ⟨hr,hl,he⟩ := ordered hm h
    exact ((hx.2.resolve_left hr).not_ge (he.trans (hy.1.resolve_left hl))).elim
  · exact Subtype.ext h
  obtain ⟨hr,hl,he⟩ := ordered hm h
  exact ((hx.1.resolve_left hl).not_ge ((hy.2.resolve_left hr).trans he)).elim

end Mesh

end UniqueCFT.Geometry.Sector.Level
end
