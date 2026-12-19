module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
import StressTensor.IsingIII.WardCharge.Swap
import Mathlib.GroupTheory.Perm.Fin

/-! Contracting the distinguished slot with the first lower slot preserves
symmetry and tracelessness in the remaining slots. If one more lower slot
is available, the same contraction can be read from the skew part. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

variable {E : Type*} [AddCommGroup E] {n : ℕ} {L : Index (n+2) → E}

theorem skew_cons (L : Index (n+2) → E) (i j : Fin 3) (w : Index n) :
    skew L (Fin.cons i (Fin.cons j w)) = slice L w i j - slice L w j i := by
  rw [skew, ← Fin.succ_zero_eq_one, WardCharge.cons_swap]
  rfl

theorem traceHead_symmetric (hs : lowerSymmetric L) : Symmetric (traceHead L) := by
  intro v σ
  refine Finset.sum_congr rfl ?_
  intro a _
  let τ := Equiv.Perm.decomposeFin.symm (0, σ)
  have he : (Fin.cons a v : Index (n+1)) ∘ τ = Fin.cons a (v ∘ σ) := by
    funext i
    cases i using Fin.cases <;> simp [τ]
  rw [← he]
  exact hs a (Fin.cons a v) τ

theorem traceHead_tracefree (ht : lowerTracefree L) : Tracefree (traceHead L) := by
  intro v k l h
  unfold traceHead
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simpa only [← Fin.cons_update] using
    ht a (Fin.cons a v) k.succ l.succ (mt Fin.succ_inj.mp h)

/-- In each summand the transposed term contributes a lower trace.
The other term contracts the head after interchanging two lower slots. -/
theorem traceHead_skew {L : Index (n+3) → E} (hs : lowerSymmetric L) (ht : lowerTracefree L)
    (i : Fin 3) (w : Index n) :
    traceHead L (Fin.cons i w) =
      ∑ a : Fin 3, skew L (Fin.cons a (Fin.cons i (Fin.cons a w))) := by
  have hz := ht i (Fin.cons i (Fin.cons i w)) 0 (Fin.succ 0) (Fin.succ_ne_zero _).symm
  simp only [Fin.update_cons_zero, ← Fin.cons_update] at hz
  simp only [skew_cons, slice, Finset.sum_sub_distrib, hz, sub_zero]
  refine Finset.sum_congr rfl ?_
  intro a _
  have he := hs a (Fin.cons i (Fin.cons a w)) (Equiv.swap 0 (Fin.succ 0))
  rw [WardCharge.cons_swap] at he
  exact he

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
