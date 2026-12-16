module

public import UniqueCFT.Lattice.Sharp.Tile
public import Mathlib.Data.Pi.Interval

/-!
# A common report at fixed physical resolution

Select all tiles meeting a fixed bounded set. The lattice sites in those
tiles carry canonical labels, which are eventually surjective. No
subsequence or relabeling is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter Bornology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)

variable {a h : ℝ} {U : Set Position} {j : Site}

theorem tile_finite (hU : IsBounded U) (hh : 0 < h) :
    (translationSite h '' U).Finite := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  refine (Set.finite_Icc (fun _ : Fin 3 => ⌊-R / h⌋) (fun _ : Fin 3 => ⌊R / h⌋)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hb (i : Fin 3) : |z i| ≤ R := (norm_le_pi_norm z i).trans (hR z hz)
  exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).1 hh.le),
    fun i => Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hb i)).2 hh.le)⟩

/-- Exactly the labels of the tiles meeting U. -/
def tileSet (hU : IsBounded U) (hh : 0 < h) := (tile_finite hU hh).toFinset

theorem mem_tileSet (hU : IsBounded U) (hh : 0 < h) :
    j ∈ tileSet hU hh ↔ ∃ x ∈ U, translationSite h x = j :=
  (tile_finite hU hh).mem_toFinset

variable (T : Finset Site)

/-- All sites used by this finite list of tiles. -/
def sensed (a h : ℝ) := T.biUnion (tile a h)

theorem mem_sensed (ha : 0 < a) (hh : 0 < h) :
    j ∈ sensed T a h ↔ translationSite h (latticePoint a j) ∈ T := by
  simp only [sensed, Finset.mem_biUnion, mem_tile ha hh]
  exact ⟨fun ⟨_, hk, he⟩ => he.symm ▸ hk, fun hj => ⟨_, hj, rfl⟩⟩

def tileLabel (ha : 0 < a) (hh : 0 < h) (j : ↥(sensed T a h)) : ↥T :=
  ⟨_, (mem_sensed T ha hh).mp j.property⟩

theorem tileLabel_sites (ha : 0 < a) (hh : 0 < h) (k : ↥T) :
    cellSites (tileLabel T ha hh) k = tile a h k.val := by
  ext i
  rw [mem_cellSites, mem_tile ha hh]
  constructor
  · rintro ⟨_, e⟩
    exact congrArg Subtype.val e
  · intro he
    exact ⟨(mem_sensed T ha hh).mpr (he.symm ▸ k.property), Subtype.ext he⟩

theorem tileLabel_distance (ha : 0 < a) (hh : 0 < h) (i j : ↥(sensed T a h))
    (he : tileLabel T ha hh j = tileLabel T ha hh i) :
    dist (latticePoint a i.val) (latticePoint a j.val) ≤ h :=
  tile_distance ha hh (congrArg Subtype.val he) ((mem_tile ha hh).mpr rfl)

theorem sensed_cover (hU : IsBounded U) (ha : 0 < a) (hh : 0 < h)
    (hj : latticePoint a j ∈ U) : j ∈ sensed (tileSet hU hh) a h :=
  (mem_sensed _ ha hh).mpr ((mem_tileSet hU hh).mpr ⟨_, hj, rfl⟩)

theorem sensed_near (hU : IsBounded U) (ha : 0 < a) (hh : 0 < h)
    (hj : j ∈ sensed (tileSet hU hh) a h) : ∃ x ∈ U, dist (latticePoint a j) x ≤ h := by
  obtain ⟨x, hx, hxe⟩ := (mem_tileSet hU hh).mp ((mem_sensed _ ha hh).mp hj)
  exact ⟨x, hx, tile_distance ha hh hxe ((mem_tile ha hh).mpr rfl)⟩

variable {a : ℕ → ℝ}

theorem tileLabel_surjective (ha : IsVanishingMesh a) (hh : 0 < h) :
    ∀ᶠ n in atTop, Function.Surjective (tileLabel T (ha.1 n) hh) := by
  apply eventually_all.mpr
  intro k
  filter_upwards [(tendsto_tile_count ha hh k.val).eventually_const_lt (pow_pos hh _)] with n hn
  have hc := pos_of_mul_pos_right hn (pow_pos (ha.1 n) _).le
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
  rw [← tileLabel_sites T (ha.1 n) hh k, mem_cellSites] at hi
  obtain ⟨hi, he⟩ := hi
  exact ⟨⟨i, hi⟩, he⟩

end UniqueCFT.Sharp

end
