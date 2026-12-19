module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Trace.Basic

/-! For a lower symmetric, lower tracefree tensor the only remaining
trace to test is the contraction of the first two slots. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

variable {E : Type*} [AddCommGroup E] {n : ℕ} {L : Index (n+2) → E}

private theorem head_lower (hs : lowerSymmetric L) (hz : ∀ w, traceHead L w = 0)
    (v : Index (n+1)) (l : Fin (n+1)) :
    (∑ a : Fin 3, L (Fin.cons a (Function.update v l a))) = 0 := by
  let σ := Equiv.swap 0 l
  have he : σ 0 = l := Equiv.swap_apply_left 0 l
  refine Eq.trans (Finset.sum_congr rfl ?_) (hz (Fin.tail (v ∘ σ)))
  intro a _
  have h : Function.update v l a ∘ σ = Fin.cons a (Fin.tail (v ∘ σ)) := by
    rw [← he, Function.update_comp_eq_of_injective _ σ.injective]
    simpa only [Fin.cons_self_tail] using
      Fin.update_cons_zero ((v ∘ σ) 0) (Fin.tail (v ∘ σ)) a
  rw [← h]
  exact (hs a (Function.update v l a) σ).symm

theorem tracefree_of_traceHead (hs : lowerSymmetric L) (ht : lowerTracefree L)
    (hz : ∀ w, traceHead L w = 0) : Tracefree L := by
  intro v k l h
  rw [← Fin.cons_self_tail v]
  cases k using Fin.cases with
  | zero =>
    cases l using Fin.cases with
    | zero => exact (h rfl).elim
    | succ l =>
      simp only [Fin.update_cons_zero, ← Fin.cons_update]
      exact head_lower hs hz (Fin.tail v) l
  | succ k =>
    cases l using Fin.cases with
    | zero =>
      simp only [← Fin.cons_update, Fin.update_cons_zero]
      exact head_lower hs hz (Fin.tail v) k
    | succ l =>
      simp only [← Fin.cons_update]
      exact ht (v 0) (Fin.tail v) k l (mt Fin.succ_inj.mpr h)

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
