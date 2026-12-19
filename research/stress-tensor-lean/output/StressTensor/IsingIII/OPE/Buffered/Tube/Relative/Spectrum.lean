module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Phase
import Mathlib.Algebra.BigOperators.Fin

/-! Merging adjacent frequencies preserves the spectral region. Each
surviving tail is an original tail, and the total momentum is unchanged. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction QFTInfra.Foundation UniqueCFT.GNS

variable {n : ℕ}

/-- Choose the left or right member of the adjacent pair as the deleted slot. -/
def slot (b : Bool) (i : Fin n) : Fin (n + 1) := if b then i.succ else i.castSucc

private theorem slot_bounds (b : Bool) (i : Fin n) :
    i.castSucc ≤ slot b i ∧ slot b i ≤ i.succ := by
  unfold slot
  split
  · exact ⟨i.castSucc_lt_succ.le, le_rfl⟩
  · exact ⟨le_rfl, i.castSucc_lt_succ.le⟩

private theorem tail_slot (b : Bool) (i k : Fin n) :
    i.succ.succAbove k ≤ slot b i ↔ k ≤ i := by
  have hb := slot_bounds b i
  unfold Fin.succAbove
  split <;>
    simp only [Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem tail_kept (b : Bool) (i k l : Fin n) :
    i.succ.succAbove k ≤ (slot b i).succAbove l ↔ k ≤ l := by
  have hb := slot_bounds b i
  unfold Fin.succAbove
  split <;> split <;>
    simp only [Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The merged list skips exactly the original tail starting between
the two adjacent slots. The skipped tail is independent of their order. -/
private theorem merged_tail (b : Bool) (i k : Fin n) (p : Momentum (n + 1)) :
    tailMomentum (flatPoint (merge (slot b i) i p)) k =
      tailMomentum (flatPoint p) (i.succ.succAbove k) := by
  unfold tailMomentum
  simp only [flatPoint_merge, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ (slot b i)]
  simp only [tail_slot, tail_kept]
  exact add_comm _ _

private theorem total_vector (p : Momentum n) :
    section43TotalMomentumFlat 2 n p = ∑ k, flatPoint p k := by
  funext μ
  simp only [section43TotalMomentumFlat, Finset.sum_apply, flatPoint, flattenCLEquivReal_symm_apply]

private theorem merged_total (j : Fin (n + 1)) (i : Fin n) (p : Momentum (n + 1)) :
    section43TotalMomentumFlat 2 n (merge j i p) = section43TotalMomentumFlat 2 (n + 1) p := by
  rw [total_vector, total_vector, Fin.sum_univ_succAbove (flatPoint p) j]
  simp only [flatPoint_merge, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  exact add_comm _ _

theorem merge_spectrum (b : Bool) (i : Fin n) {p : Momentum (n + 1)}
    (hp : p ∈ section43WightmanSpectralRegion 2 (n + 1)) :
    merge (slot b i) i p ∈ section43WightmanSpectralRegion 2 n := by
  constructor
  · apply dual_of_tailMomentum
    intro k
    rw [merged_tail]
    exact tailMomentum_dual hp.1 _
  change section43TotalMomentumFlat 2 n (merge (slot b i) i p) = 0
  rw [merged_total]
  exact hp.2

#check @slot
#check @merge_spectrum
#print axioms slot
#print axioms merge_spectrum

end StressTensor.IsingIII.OPE.Buffered.Tube
