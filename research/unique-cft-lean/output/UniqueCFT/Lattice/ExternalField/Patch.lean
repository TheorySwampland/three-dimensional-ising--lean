module

public import UniqueCFT.Analysis.OddsCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disagreement on a finite patch cover

To compare two boundary values it suffices to replace the patches on
which they differ. The deterministic cost sums over those patches.
Under a coupling the averaged cost is the sum of the individual patch
costs times the probabilities of disagreement.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical

variable {ι V : Type*} {S : Finset V}

/-- At least one observed site in the patch has different spins. -/
def PatchDiff (P : Finset V) (u v : ↥S → Bool) : Prop :=
  ∃ x : ↥S, x.val ∈ P ∧ u x ≠ v x

theorem PatchDiff.symm {P : Finset V} {u v : ↥S → Bool} (h : PatchDiff P u v) :
    PatchDiff P v u := by
  obtain ⟨x, hx, hne⟩ := h
  exact ⟨x, hx, hne.symm⟩

/-- Probability of disagreement on the indicated patch under a joint law. -/
def patchDisagreement (π : (↥S → Bool) → (↥S → Bool) → ℝ) (P : Finset V) : ℝ :=
  ∑ u, ∑ v, if PatchDiff P u v then π u v else 0

/-- Total change cost for two specified boundary configurations. -/
def patchCost (I : Finset ι) (P : ι → Finset V) (d : ι → ℝ) (u v : ↥S → Bool) : ℝ :=
  ∑ i ∈ I, if PatchDiff (P i) u v then d i else 0

variable (I : Finset ι) (P : ι → Finset V) (d : ι → ℝ)

theorem patchCost_symm (u v : ↥S → Bool) :
    patchCost I P d u v = patchCost I P d v u := by
  apply Finset.sum_congr rfl
  intro i _
  have h : PatchDiff (P i) u v ↔ PatchDiff (P i) v u := ⟨PatchDiff.symm, PatchDiff.symm⟩
  simp only [h]

theorem patchCost_average (π : (↥S → Bool) → (↥S → Bool) → ℝ) (C : ℝ) :
    (∑ u, ∑ v, π u v * (C * patchCost I P d u v)) =
      C * ∑ i ∈ I, d i * patchDisagreement π (P i) := by
  simp only [patchCost, patchDisagreement, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split <;> ring

/-- A local oscillation bound for one patch extends additively over an
arbitrary cover. Patches where the two inputs agree cost nothing. -/
theorem sub_le_patchCost (F : (↥S → Bool) → ℝ) (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, ∀ u v : ↥S → Bool, (∀ x : ↥S, x.val ∉ P i → u x = v x) → F u - F v ≤ d i)
    (u v : ↥S → Bool) :
    F u - F v ≤ patchCost I P d u v := by
  rw [patchCost, ← Finset.sum_filter]
  suffices haux : ∀ K : Finset ι, K ⊆ I → ∀ a : ↥S → Bool,
      (∀ x : ↥S, a x ≠ v x → ∃ i ∈ K, x.val ∈ P i) →
      F a - F v ≤ ∑ i ∈ K, d i by
    refine haux _ (Finset.filter_subset _ _) u ?_
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov x.val x.property
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, x, hxi, hx⟩, hxi⟩
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _ a ha
    have he : a = v := by
      funext x
      by_contra hx
      obtain ⟨i, hi, _⟩ := ha x hx
      exact Finset.notMem_empty i hi
    simp [he]
  | @insert i K hi ih =>
    intro hK a ha
    let m : ↥S → Bool := fun x => if x.val ∈ P i then v x else a x
    have hstep := h i (hK (Finset.mem_insert_self i K)) a m fun _ hx => (ite_eq_right hx).symm
    have hrest : F m - F v ≤ ∑ j ∈ K, d j := by
      apply ih (Finset.Subset.trans (Finset.subset_insert i K) hK)
      intro x hx
      have hxi : x.val ∉ P i := fun he => hx (ite_eq_left he)
      obtain ⟨j, hj, hjx⟩ := ha x (fun he => hx ((ite_eq_right hxi).trans he))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hxi hjx).elim
      · exact ⟨j, hj, hjx⟩
    rw [Finset.sum_insert hi]
    linarith only [hstep, hrest]

end UniqueCFT.Mixing
end
