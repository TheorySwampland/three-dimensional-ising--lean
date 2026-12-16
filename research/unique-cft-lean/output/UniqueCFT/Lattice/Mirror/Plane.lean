module

public import UniqueCFT.Lattice.Mirror.Outer
public import UniqueCFT.Lattice.ExternalField.Uniform
import IsingI.Harnack.Cut

/-! A thin patch has small probability of connecting to the mirror
through the agreement graph, uniformly in the outer box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Grid Wiring Mixing IsingI.BoxHit
open scoped Classical

theorem agree_union_le (M : FoldedGraph V E) (U W W' : Finset V) :
    agree M U (W ∪ W') ≤ agree M U W + agree M U W' := by
  unfold agree
  rw [← sectorAvg_add]
  refine sectorAvg_mono M fun S _ => ?_
  dsimp only [agreeAt, fkConnection]
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun B _ => ?_) (Graph.Z_pos _ _).le
  let g := doubled M.half
  have h : fkConnects g U (W ∪ W') B ↔ fkConnects g U W B ∨ fkConnects g U W' B := by
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact (Finset.mem_union.mp hy).imp (fun h => ⟨x, hx, y, h, hxy⟩)
        (fun h => ⟨x, hx, y, h, hxy⟩)
    · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
      · exact ⟨x, hx, y, Finset.mem_union_left _ hy, hxy⟩
      · exact ⟨x, hx, y, Finset.mem_union_right _ hy, hxy⟩
  dsimp only [g] at h
  by_cases h₁ : fkConnects (doubled M.half) U W B <;>
    by_cases h₂ : fkConnects (doubled M.half) U W' B <;>
    simp [h, h₁, h₂, fkMass_nonneg]

theorem patch_subset_side {i : Fin 3} {x : Site} {r : ℕ} (h : r < (x i).toNat) (N : ℕ) :
    patch N x r ⊆ (foldedBox N i).side := by
  intro v hv
  apply foldedBox_mem_side.mpr
  have he := (IsingI.Harnack.coord_bound (v.val - x) i).trans (mem_patch.mp hv)
  rw [Pi.sub_apply] at he
  omega

theorem patch_disjoint {x y : Site} {s t : ℕ} (h : s + t < latticeRadius (y - x)) (N : ℕ) :
    Disjoint (patch N x s) (patch N y t) := by
  refine Finset.disjoint_left.mpr fun v hx hy => ?_
  have ht := IsingI.Harnack.radius_triangle y v.val x
  rw [IsingI.Harnack.radius_symm y v.val] at ht
  apply h.not_ge
  rw [add_comm s t]
  exact ht.trans (Nat.add_le_add (mem_patch.mp hy) (mem_patch.mp hx))

theorem reflectBoth_plane (M : FoldedGraph V E) :
    reflectBoth M M.plane = M.plane := by
  ext x
  rw [mem_reflectBoth]
  exact or_iff_left_of_imp fun hx => by rwa [← M.invol x, M.fixed _ hx]

/-- At a fixed small fraction of the distance to the plane, a patch
and its image cost at most one quarter of the total mass. -/
theorem exists_plane_quarter (ν : CriticalState) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (i : Fin 3) (N : ℕ) (x : Site) (r : ℕ), 0 < r →
      k * r ≤ (x i).toNat →
      agree (foldedBox N i) (foldedBox N i).plane (patch N x r) ≤ 1 / 4 := by
  obtain ⟨b, C, _, _, h⟩ := exists_wired_union_plane ν
  obtain ⟨c, hc, hc'⟩ := exists_density_cost_le_half ν (2 * C)
  refine ⟨max b c, hc.trans (le_max_right _ _), ?_⟩
  intro i N x r hr hx
  have hb := (Nat.mul_le_mul_right r (le_max_left b c)).trans hx
  have hs := (Nat.mul_le_mul_right r (le_max_right b c)).trans hx
  have ht := (Nat.mul_le_mul_right r hc).trans hs
  have hu := patch_subset_side (i := i) (x := x) (r := r) (by omega) N
  refine (agree_le_full (foldedBox N i) (splits_foldedBox N i) Finset.subset_union_right
    (hu.trans Finset.subset_union_left)).trans ?_
  rw [foldedBox_full, reflectBoth_plane, wiredCorrelation_comm]
  refine (h (box N) x (reflectSite i x) r (x i).toNat hr hb i 0
    (by omega) (by simp only [reflectSite_apply, Function.update_self]; omega)
    _ _ (fun _ hv => reflectBoth_patch.mp hv) (fun _ hv => foldedBox_mem_plane.mp hv)).trans ?_
  linarith only [hc' r (x i).toNat hr hs]

/-- A single-site terminal needs no protective buffer. -/
def buffer (N : ℕ) (x : Site) (r : ℕ) : Finset ↥(box N) :=
  if r = 0 then ∅ else patch N x r

theorem exists_buffer_quarter (ν : CriticalState) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (i : Fin 3) (N : ℕ) (x : Site) (r : ℕ),
      k * r ≤ (x i).toNat →
      agree (foldedBox N i) (foldedBox N i).plane (buffer N x r) ≤ 1 / 4 := by
  obtain ⟨k, hk, h⟩ := exists_plane_quarter ν
  refine ⟨k, hk, ?_⟩
  intro i N x r hr
  rcases r.eq_zero_or_pos with rfl | hp
  · simp only [buffer, ite_true]
    simp [agree, sectorAvg, agreeAt, fkConnection, fkConnects]
  · rw [buffer, ite_eq_right hp.ne']
    exact h i N x r hp hr

end UniqueCFT.Mirror
end
