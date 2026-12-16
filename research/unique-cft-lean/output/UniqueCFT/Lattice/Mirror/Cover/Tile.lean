module

public import IsingI.Harnack.Cut

/-! A horizontal strip of the surface of a lattice cube has one fixed
coordinate, one coordinate of size O(h), and one of size O(r).
This description also includes the top face when r is less than 2h. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

/-- The strip includes its lower edge but excludes its upper edge. -/
def Band (r h : ℕ) (i : Fin 3) (x : Site) : Prop :=
  latticeRadius x = r ∧ h ≤ (x i).toNat ∧ (x i).toNat < 2 * h

/-- A coordinate interval of integer diameter at most s. -/
def Cell (L s k : ℕ) (z : ℤ) : Prop :=
  z.natAbs ≤ L ∧ (z + L).toNat / (s + 1) = k

variable {L s k r h M : ℕ} {x y : Site} {i : Fin 3}

theorem exists_cell {z : ℤ} (hz : z.natAbs ≤ L) (s : ℕ) :
    ∃ j : Fin (2 * L / (s + 1) + 1), Cell L s j.val z := by
  have hu : (z + L).toNat ≤ 2 * L := by omega
  exact ⟨⟨_, Nat.lt_succ_of_le (Nat.div_le_div_right (c := s + 1) hu)⟩, hz, rfl⟩

theorem Cell.diameter {a b : ℤ} (ha : Cell L s k a) (hb : Cell L s k b) :
    (a - b).natAbs ≤ s := by
  have hm (z : ℤ) := Nat.mod_add_div (z + L).toNat (s + 1)
  have ha' := hm a
  have hb' := hm b
  rw [ha.2] at ha'
  rw [hb.2] at hb'
  have hma := Nat.mod_lt (a + L).toNat (show 0 < s + 1 by omega)
  have hmb := Nat.mod_lt (b + L).toNat (show 0 < s + 1 by omega)
  have := ha.1
  have := hb.1
  omega

/-- A tile records three axes, the sign of the fixed coordinate, and
two finite interval indices. Empty tiles may be discarded. -/
abbrev Tile (r h s : ℕ) :=
  Fin 3 × Fin 3 × Fin 3 × Bool × Fin (2 * (2 * h) / (s + 1) + 1) ×
    Fin (2 * r / (s + 1) + 1)

def Tile.Contains (p : Tile r h s) (x : Site) : Prop :=
  let (j, a, b, e, u, v) := p
  (∀ k, k = j ∨ k = a ∨ k = b) ∧ x j = (if e then (r : ℤ) else -(r : ℤ)) ∧
    Cell (2 * h) s u.val (x a) ∧ Cell r s v.val (x b)

/-- If the face axis is the height axis then all coordinates are small.
Otherwise the height itself supplies the short side of the strip. -/
theorem Band.exists_tile (hx : Band r h i x) (s : ℕ) :
    ∃ p : Tile r h s, p.Contains x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty) (fun j => (x j).natAbs)
  have hj' : (x j).natAbs = r := hj.symm.trans hx.1
  have haxis : ∀ i j : Fin 3, ∃ a b, (∀ k, k = j ∨ k = a ∨ k = b) ∧ (a = i ∨ j = i) :=
    by decide
  obtain ⟨a, b, hab, ha⟩ := haxis i j
  have hi : (x i).natAbs ≤ 2 * h := by
    have := hx.2.1
    have := hx.2.2
    omega
  have ha' : (x a).natAbs ≤ 2 * h := by
    rcases ha with rfl | rfl
    · exact hi
    · exact (coord_bound x a).trans (hx.1.le.trans (hj'.ge.trans hi))
  obtain ⟨u, hu⟩ := exists_cell ha' s
  obtain ⟨v, hv⟩ := exists_cell ((coord_bound x b).trans hx.1.le) s
  by_cases he : 0 ≤ x j
  · exact ⟨(j, a, b, true, u, v), hab, by simp; omega, hu, hv⟩
  · exact ⟨(j, a, b, false, u, v), hab, by simp; omega, hu, hv⟩

/-- Any member of a nonempty tile is a valid lattice patch center. -/
theorem Tile.diameter {p : Tile r h s} (hx : p.Contains x) (hy : p.Contains y) :
    latticeRadius (x - y) ≤ s := by
  obtain ⟨j, a, b, e, u, v⟩ := p
  obtain ⟨haxes, hj, ha, hb⟩ := hx
  obtain ⟨_, hj', ha', hb'⟩ := hy
  refine Finset.sup_le fun i _ => ?_
  simp only [Pi.sub_apply]
  rcases haxes i with rfl | rfl | rfl
  · simp [hj, hj']
  · exact ha.diameter ha'
  · exact hb.diameter hb'

end UniqueCFT.Mirror.Cover
end
