module

public import UniqueCFT.Conformal.Deformation.PartitionOverlap
import Mathlib.Data.Fintype.EquivFin

/-! Enumerating patches in order of increasing dyadic radius. Every time
step inserts exactly one cutoff into the cumulative deformation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling Finset

def layerSize (N j : ℕ) : ℕ := #(layer N j)

/-- Time of a patch in the deformation path. Within a layer the choice
of order is immaterial. -/
def patchTime (N : ℕ) (p : Position) : ℕ :=
  patchOffset (layerSize N) p.1 +
    if h : p.2 ∈ layer N p.1 then ((layer N p.1).equivFin ⟨p.2, h⟩).val else 0

def patchPrefix (N K t : ℕ) : Finset Position :=
  (grid N K).filter fun p => patchTime N p < t

variable {N K j t : ℕ} {p q : Position}

theorem patchOffset_mono (n : ℕ → ℕ) : Monotone (patchOffset n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [patchOffset, patchOffset, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

theorem patchTime_eq (hp : p ∈ grid N K) :
    patchTime N p = patchOffset (layerSize N) p.1 +
      ((layer N p.1).equivFin ⟨p.2, (mem_grid.mp hp).2⟩).val := by
  rw [patchTime, dite_eq_left (mem_grid.mp hp).2]

theorem patchTime_lt (hp : p ∈ grid N K) :
    patchTime N p < patchOffset (layerSize N) (p.1 + 1) := by
  rw [patchTime_eq hp, patchOffset, patchOffset, sum_range_succ]
  exact Nat.add_lt_add_left (Fin.isLt _) _

theorem patchTime_order (hp : p ∈ grid N K) (hq : q ∈ grid N K) (h : p.1 < q.1) :
    patchTime N p < patchTime N q := by
  rw [patchTime_eq hq]
  exact (patchTime_lt hp).trans_le ((patchOffset_mono _ h).trans (Nat.le_add_right _ _))

theorem patchTime_inj (hp : p ∈ grid N K) (hq : q ∈ grid N K)
    (h : patchTime N p = patchTime N q) : p = q := by
  have h₁ : p.1 = q.1 := le_antisymm
    (le_of_not_gt fun h' => h.symm.not_lt (patchTime_order hq hp h'))
    (le_of_not_gt fun h' => h.not_lt (patchTime_order hp hq h'))
  rcases p with ⟨a, z⟩
  rcases q with ⟨b, w⟩
  change a = b at h₁
  subst b
  rw [patchTime_eq hp, patchTime_eq hq] at h
  have he := (layer N a).equivFin.injective (Fin.ext (Nat.add_left_cancel h))
  exact congrArg (Prod.mk a) (congrArg Subtype.val he)

theorem patchTime_exists (hj : j ≤ K) (ht : t < layerSize N j) :
    ∃ p ∈ grid N K, p.1 = j ∧ patchTime N p = patchOffset (layerSize N) j + t := by
  let e := (layer N j).equivFin
  let a : Fin #(layer N j) := ⟨t, ht⟩
  let z := e.symm a
  have hp : (j, z.val) ∈ grid N K := mem_grid.mpr ⟨hj, z.property⟩
  refine ⟨(j, z.val), hp, rfl, ?_⟩
  rw [patchTime_eq hp]
  exact congrArg (fun k => patchOffset (layerSize N) j + k.val) (e.apply_symm_apply a)

theorem patchPrefix_subset (N K t : ℕ) : patchPrefix N K t ⊆ grid N K := filter_subset _ _

theorem patchPrefix_zero (N K : ℕ) : patchPrefix N K 0 = ∅ := by simp [patchPrefix]

theorem patchPrefix_end (N K : ℕ) :
    patchPrefix N K (patchOffset (layerSize N) (K + 1)) = grid N K := by
  exact filter_true_of_mem fun p hp => (patchTime_lt hp).trans_le
    (patchOffset_mono _ (Nat.succ_le_succ (mem_grid.mp hp).1))

theorem notMem_patchPrefix (N K : ℕ) (p : Position) : p ∉ patchPrefix N K (patchTime N p) := by
  simp [patchPrefix]

theorem patchPrefix_next (hp : p ∈ grid N K) :
    patchPrefix N K (patchTime N p + 1) = insert p (patchPrefix N K (patchTime N p)) := by
  ext q
  simp only [patchPrefix, mem_filter, mem_insert]
  constructor
  · rintro ⟨hq, ht⟩
    exact (Nat.lt_succ_iff_lt_or_eq.mp ht).symm.imp
      (patchTime_inj hq hp) (fun ht' => ⟨hq, ht'⟩)
  · rintro (rfl | ⟨hq, ht⟩)
    · exact ⟨hp, Nat.lt_succ_self _⟩
    · exact ⟨hq, Nat.lt_succ_of_lt ht⟩

end UniqueCFT.Observation.Deformation
end
