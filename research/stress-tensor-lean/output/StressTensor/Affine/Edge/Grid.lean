module

public import StressTensor.Affine.Edge.Cut

/-! Uniform low block parameters for an arbitrary translated lattice cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {l w n : ℕ} {D : Finset Site} {a o : Site} {b : Site → ℝ}
  {ν : CriticalState} {B s ρ M : ℝ}

theorem cut_resolution (h : Region D a l) (hw : 0 < w) (hl : w ≤ l)
    (i j : ↥D) (he : cut D a hw hl i = cut D a hw hl j) :
    latticeRadius (i.val - j.val) < 2*w :=
  cut_diameter h hw hl _ _ ((mem_sites _ _ _).mpr ⟨j.property, rfl⟩)
    _ ((mem_sites _ _ _).mpr ⟨i.property, he⟩)

theorem cut_partition (h : Region D a l) (hw : 0 < w) (hl : w ≤ l)
    (hn : 2*w ≤ n) (hc : OnCoarseGrid D n o b)
    (hs : 1 ≤ s) (hu : (2:ℝ)*w ≤ s) (hρ : 0 < ρ) (hv : s*ρ ≤ w)
    (hB : 0 ≤ B) (hb : ∀ i ∈ D, b i ^ 2 ≤ B / varianceScale ν s) (d : Fin 3) :
    Partition ν (cut D a hw hl) b s ρ 3 B d := by
  have hs' := zero_lt_one.trans_le hs
  refine ⟨hs, hρ, hB, hb, fun k _ => ?_, fun k i hi j hj => ?_, fun k => ?_⟩
  · exact (pow_le_pow_left₀ (by positivity) hv 3).trans (by exact_mod_cast cut_volume h hw hl k)
  · have hh : latticeRadius (j-i)+1 ≤ 2*w := cut_diameter h hw hl k i hi j hj
    exact le_trans (by exact_mod_cast hh) hu
  exact sparse_grid (by omega : 0 < n) hc (sites_subset _ k) (cut_rectangle h hw hl k)
    (fun i hi j hj => (cut_diameter h hw hl k i hi j hj).trans_le hn) d

theorem card_index_bound (hs : 0 < s) (hρ : 0 < ρ)
    (hl : (l:ℝ) ≤ M*s) (hw : s*ρ ≤ w) :
    (Fintype.card (Index l w):ℝ) ≤ (M/ρ)^3 := by
  have hq : ((l/w:ℕ):ℝ)*w ≤ l := by exact_mod_cast Nat.div_mul_le_self l w
  rw [card_index, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [le_div_iff₀ hρ]
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ((l/w:ℕ):ℝ)*(s*ρ) := by ring
    _ ≤ ((l/w:ℕ):ℝ)*w := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ M*s := hq.trans hl
    _ = _ := mul_comm _ _

end StressTensor.Affine.Edge
end
