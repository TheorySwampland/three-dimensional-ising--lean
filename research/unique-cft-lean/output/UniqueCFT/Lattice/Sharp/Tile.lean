module

public import UniqueCFT.Lattice.Sharp.TraceSpin
public import NonzeroQFT.EuclideanCutoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Half-open magnetic windows

A cell is specified in physical coordinates before the lattice mesh is
chosen. Integer endpoints use ceilings, including at negative positions.
Each cell has the prescribed asymptotic volume and is eventually occupied.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)

abbrev Position := Fin 3 → ℝ

/-- Lattice sites in the physical half-open cube with lower corner x
and side h. -/
def cubeSites (a h : ℝ) (x : Position) : Finset Site :=
  Fintype.piFinset fun i => Finset.Ico ⌈x i / a⌉ ⌈(x i + h) / a⌉

/-- One tile of the regular grid of physical spacing h. -/
def tile (a h : ℝ) (k : Site) := cubeSites a h (latticePoint h k)

variable {a h : ℝ} {x : Position} {j k : Site}

theorem mem_cubeSites (ha : 0 < a) :
    j ∈ cubeSites a h x ↔
      ∀ i, x i ≤ latticePoint a j i ∧ latticePoint a j i < x i + h := by
  simp only [cubeSites, Fintype.mem_piFinset, Finset.mem_Ico, Int.ceil_le,
    Int.lt_ceil, div_le_iff₀' ha, lt_div_iff₀' ha, latticePoint]

theorem mem_tile (ha : 0 < a) (hh : 0 < h) :
    j ∈ tile a h k ↔ translationSite h (latticePoint a j) = k := by
  rw [tile, mem_cubeSites ha, funext_iff]
  simp only [translationSite, Int.floor_eq_iff, le_div_iff₀' hh, div_lt_iff₀' hh,
    latticePoint, mul_add, mul_one]

theorem tile_distance (ha : 0 < a) (hh : 0 < h) (hx : translationSite h x = k)
    (hj : j ∈ tile a h k) : dist (latticePoint a j) x ≤ h := by
  refine (dist_pi_le_iff hh.le).mpr fun i => ?_
  obtain ⟨hl, hu⟩ := (mem_cubeSites ha).mp hj i
  have h₁ := Int.floor_eq_iff.mp (congrFun hx i : ⌊x i / h⌋ = k i)
  have h₂ := (le_div_iff₀' hh).mp h₁.1
  have h₃ := (div_lt_iff₀' hh).mp h₁.2
  rw [Real.dist_eq, abs_le]
  change h * (k i : ℝ) ≤ _ at hl
  change _ < h * (k i : ℝ) + h at hu
  constructor <;> linarith

variable {a : ℕ → ℝ}

theorem tendsto_ceil_mesh (ha : IsVanishingMesh a) (v : ℝ) :
    Tendsto (fun n => a n * (⌈v / a n⌉ : ℝ)) atTop (𝓝 v) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => v + a n) atTop (𝓝 v) by
      simpa using (ha.2.const_add v)) ?_ ?_
  · exact fun n => (div_le_iff₀' (ha.1 n)).mp (Int.le_ceil _)
  · intro n
    have h := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (v / a n)).le (ha.1 n).le
    rwa [mul_add, mul_div_cancel₀ _ (ha.1 n).ne', mul_one] at h

theorem tendsto_interval_count (ha : IsVanishingMesh a) (hh : 0 < h) (v : ℝ) :
    Tendsto (fun n => a n * ((Finset.Ico ⌈v / a n⌉ ⌈(v + h) / a n⌉).card : ℝ))
      atTop (𝓝 h) := by
  have ht := (tendsto_ceil_mesh ha (v + h)).sub (tendsto_ceil_mesh ha v)
  rw [add_sub_cancel_left] at ht
  refine ht.congr fun n => ?_
  rw [← mul_sub, ← Int.cast_sub, ← Int.card_Ico_of_le _ _
    (Int.ceil_mono (div_le_div_of_nonneg_right (le_add_of_nonneg_right hh.le) (ha.1 n).le)),
    Int.cast_natCast]

theorem tendsto_cube_count (ha : IsVanishingMesh a) (hh : 0 < h) (x : Position) :
    Tendsto (fun n => a n ^ 3 * ((cubeSites (a n) h x).card : ℝ)) atTop (𝓝 (h ^ 3)) := by
  have ht := tendsto_finsetProd Finset.univ fun i _ => tendsto_interval_count ha hh (x i)
  simpa only [cubeSites, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_mul_distrib,
    Fin.prod_const] using ht

theorem tendsto_tile_count (ha : IsVanishingMesh a) (hh : 0 < h) (k : Site) :
    Tendsto (fun n => a n ^ 3 * ((tile (a n) h k).card : ℝ)) atTop (𝓝 (h ^ 3)) :=
  tendsto_cube_count ha hh _

end UniqueCFT.Sharp

end
