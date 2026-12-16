module

public import UniqueCFT.Observation.Tiling
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Pointwise geometry of the dyadic observation. Half-open cells assign
every face, edge and corner to a unique cell, including at a change of scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

abbrev Space := Fin 3 → ℝ

/-- The half-open observation cube of radius d. -/
def cube (d : ℝ) : Set Space := {x | ∀ i, -d ≤ x i ∧ x i < d}

/-- A cell of width r with lower corner r z. -/
def tile (r : ℝ) (z : Index) : Set Space :=
  {x | ∀ i, z i * r ≤ x i ∧ x i < (z i + 1 : ℝ) * r}

/-- Lower index in units of the mesh. -/
def locate (r : ℝ) (x : Space) : Index := fun i => ⌊x i / r⌋

/-- Mesh size in layer k. The core and the first outer layer both use 1/N. -/
def width (N k : ℕ) : ℝ := (2 : ℝ) ^ (k - 1) / N

/-- The physical region corresponding to layer k. -/
def region : ℕ → Set Space
  | 0 => cube 1
  | k + 1 => cube (2 ^ (k + 1)) \ cube (2 ^ k)

variable {x : Space} {z : Index} {r : ℝ} {N k : ℕ}

theorem width_pos (hN : 0 < N) (k : ℕ) : 0 < width N k := by
  unfold width
  positivity

theorem locate_eq_iff (hr : 0 < r) : locate r x = z ↔ x ∈ tile r z := by
  simp only [funext_iff, locate, Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr, tile,
    Set.mem_ofPred_eq]

theorem locate_mem_box (hr : 0 < r) (n : ℕ) :
    locate r x ∈ box n ↔ x ∈ cube (n * r) := by
  simp only [mem_box, locate, Int.le_floor, Int.floor_lt, Int.cast_neg, Int.cast_natCast,
    le_div_iff₀ hr, div_lt_iff₀ hr, neg_mul, cube, Set.mem_ofPred_eq]

/-- Layer membership is equivalent to membership of the unique physical
cell index. This also identifies both sides of each interface. -/
theorem locate_mem_layer (hN : 0 < N) (k : ℕ) :
    locate (width N k) x ∈ layer N k ↔ x ∈ region k := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have h : (N : ℝ) * width N k = (2 : ℝ) ^ (k - 1) := by
    unfold width
    field_simp
  cases k with
  | zero => rw [layer_zero, locate_mem_box (width_pos hN _), h]; simp [region]
  | succ k =>
    rw [layer_succ, Finset.mem_sdiff, locate_mem_box (width_pos hN _),
      locate_mem_box (width_pos hN _), Nat.cast_mul, Nat.cast_ofNat, mul_assoc, h]
    simp [region, pow_succ, mul_comm]

theorem tile_subset_region (hN : 0 < N) (hz : z ∈ layer N k) :
    tile (width N k) z ⊆ region k := by
  intro y hy
  rw [← locate_mem_layer hN, (locate_eq_iff (width_pos hN _)).mpr hy]
  exact hz

theorem cube_mono {a b : ℝ} (h : a ≤ b) : cube a ⊆ cube b :=
  fun _ hx i => ⟨(neg_le_neg h).trans (hx i).1, (hx i).2.trans_le h⟩

theorem region_subset (k : ℕ) : region k ⊆ cube (2 ^ k) := by
  cases k
  · simp [region]
  · exact Set.sdiff_subset

theorem region_index_unique {j : ℕ} (hj : x ∈ region j) (hk : x ∈ region k) : j = k := by
  have hlt {a b : ℕ} (hab : a < b) (ha : x ∈ region a) (hb : x ∈ region b) : False := by
    cases b with
    | zero => omega
    | succ b =>
      have hpow : (2 : ℝ) ^ a ≤ 2 ^ b :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hab)
      exact hb.2 (cube_mono hpow (region_subset a ha))
  exact le_antisymm (not_lt.mp fun h => hlt h hk hj) (not_lt.mp fun h => hlt h hj hk)

/-- Every physical point of the finite observation belongs to one dyadic layer. -/
theorem exists_region (K : ℕ) (hx : x ∈ cube (2 ^ K)) : ∃ k ≤ K, x ∈ region k := by
  induction K with
  | zero => exact ⟨0, le_rfl, by simpa [region] using hx⟩
  | succ K ih =>
    by_cases h : x ∈ cube (2 ^ K)
    · obtain ⟨k, hk, hy⟩ := ih h
      exact ⟨k, hk.trans (Nat.le_succ _), hy⟩
    · exact ⟨K + 1, le_rfl, hx, h⟩

/-- A finite observation of radius 2^K is tiled exactly once by actual
three-dimensional cells, with no exceptional set of faces to discard. -/
theorem existsUnique_tile (hN : 0 < N) (K : ℕ) (hx : x ∈ cube (2 ^ K)) :
    ∃! p : ℕ × Index, p.1 ≤ K ∧ p.2 ∈ layer N p.1 ∧ x ∈ tile (width N p.1) p.2 := by
  obtain ⟨k, hk, hy⟩ := exists_region K hx
  refine ⟨(k, locate (width N k) x),
    ⟨hk, (locate_mem_layer hN k).mpr hy, (locate_eq_iff (width_pos hN k)).mp rfl⟩, ?_⟩
  rintro ⟨j, z⟩ ⟨_, hz, htile⟩
  have he : j = k := region_index_unique (tile_subset_region hN hz htile) hy
  subst j
  exact Prod.ext rfl ((locate_eq_iff (width_pos hN k)).mpr htile).symm

end UniqueCFT.Observation.Tiling
end
