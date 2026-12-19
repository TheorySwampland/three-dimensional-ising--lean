module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
import Mathlib.GroupTheory.Perm.Fin

/-! Permuting a tensor with symmetric lower slots only changes the
choice of its first slot. Antisymmetrizing the first two slots therefore
amounts to taking a difference of two such choices. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open Function (update)

variable {n : ℕ} {E : Type*}

/-- The first slot determines the value on the whole permutation orbit. -/
theorem lowerSymmetric.permute {L : Index (n+1) → E} (hs : lowerSymmetric L)
    (v : Index (n+1)) (σ : Equiv.Perm (Fin (n+1))) :
    L (v ∘ σ) = L (v ∘ Equiv.swap 0 (σ 0)) := by
  obtain ⟨⟨k, τ⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  rw [Equiv.Perm.decomposeFin_symm_apply_zero]
  let w := v ∘ Equiv.swap 0 k
  have he : v ∘ Equiv.Perm.decomposeFin.symm (k, τ) =
      Fin.cons (w 0) (Fin.tail w ∘ τ) := by
    funext i
    cases i using Fin.cases <;> simp [w, Fin.tail]
  rw [he]
  exact (hs (w 0) (Fin.tail w) τ).trans (congrArg L (Fin.cons_self_tail w))

theorem lowerSymmetric.skew_permute [Sub E] {L : Index (n+2) → E} (hs : lowerSymmetric L)
    (v : Index (n+2)) (σ : Equiv.Perm (Fin (n+2))) :
    skew L (v ∘ σ) = L (v ∘ Equiv.swap 0 (σ 0)) - L (v ∘ Equiv.swap 0 (σ 1)) := by
  have he := hs.permute v ((Equiv.swap 0 1).trans σ)
  rw [Equiv.trans_apply, Equiv.swap_apply_left] at he
  exact congrArg₂ (· - ·) (hs.permute v σ) he

theorem Tracefree.permute [AddCommMonoid E] {T : Index n → E} (ht : Tracefree T)
    (σ : Equiv.Perm (Fin n)) : Tracefree (fun v => T (v ∘ σ)) := by
  have he (v : Index n) (k : Fin n) (a : Fin 3) :
      update v k a ∘ σ = update (v ∘ σ) (σ.symm k) a := by
    simpa only [Equiv.apply_symm_apply] using
      Function.update_comp_eq_of_injective v σ.injective (σ.symm k) a
  intro v k l h
  simp only [he]
  exact ht _ _ _ (σ.symm.injective.ne h)

theorem Tracefree.skew [AddCommGroup E] {L : Index (n+2) → E} (ht : Tracefree L) :
    Tracefree (Rank.skew L) := by
  intro v k l h
  unfold Rank.skew
  rw [Finset.sum_sub_distrib, ht v k l h, ht.permute (Equiv.swap 0 1) v k l h, sub_zero]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
